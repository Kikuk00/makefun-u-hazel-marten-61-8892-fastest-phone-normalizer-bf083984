// Fastest Phone Normalizer: one pass over the input bytes.
//
// The whole input is read once into a Buffer and scanned byte by byte.
// Digits of the current line are kept as small integers in a reused
// array, and answers are written into a preallocated output Buffer, so
// no per-line strings and no regular expressions are involved. The
// seven steps of the task are applied in order for every line:
// extension, characters, international prefix, calling code, trunk
// prefix, national number, answer.

import { readdirSync, readFileSync, writeFileSync } from "node:fs";

// Byte classes for the number part: 1 = noise, 2 = plus,
// 3 = a letter or # (which starts the extension tail), 0 = anything
// else, which makes the line INVALID. Digits and line ends are
// recognised before this table is consulted.
const CLS = new Uint8Array(256);
for (const ch of " \t-./()") CLS[ch.charCodeAt(0)] = 1;
CLS[43] = 2; // +
CLS[35] = 3; // #
for (let c = 65; c <= 90; c++) CLS[c] = 3; // A-Z
for (let c = 97; c <= 122; c++) CLS[c] = 3; // a-z

// The 46 calling codes of the table. Each row is the code, then 1 if
// the country has trunk prefix 0 (0 for none), then the national
// number lengths it allows. Italy (39) has no trunk prefix and its
// national number may begin with 0; that case is handled where the
// first national digit is checked.
const ROWS = [
  [1, 0, 10],
  [20, 1, 8, 9, 10], [27, 1, 9], [30, 0, 10], [31, 1, 9],
  [32, 1, 8, 9], [33, 1, 9], [34, 0, 9], [39, 0, 6, 7, 8, 9, 10, 11],
  [40, 1, 9], [41, 1, 9], [44, 1, 9, 10], [45, 0, 8],
  [46, 1, 7, 8, 9], [47, 0, 8], [48, 0, 9],
  [49, 1, 6, 7, 8, 9, 10, 11], [51, 1, 8, 9], [52, 0, 10],
  [55, 1, 10, 11], [56, 0, 9], [60, 1, 8, 9, 10], [61, 1, 9],
  [64, 1, 8, 9, 10], [65, 0, 8], [66, 1, 8, 9], [81, 1, 9, 10],
  [82, 1, 8, 9, 10], [84, 1, 9, 10], [86, 1, 10, 11], [90, 1, 10],
  [91, 1, 10], [92, 1, 9, 10], [94, 1, 9],
  [212, 1, 9], [234, 1, 8, 10], [254, 1, 9], [351, 0, 9],
  [353, 1, 7, 8, 9], [380, 1, 9], [420, 0, 9], [852, 0, 8],
  [886, 1, 8, 9], [966, 1, 9], [971, 1, 8, 9], [972, 1, 8, 9],
];

// Packed lookup by two-digit and by three-digit prefix. The packed
// value holds one bit per allowed national length (bit L for length
// L, so Nigeria's 8 and 10 set bits 8 and 10 and length 9 fails) and
// the trunk flag in bit 12. No calling code begins with another, so
// at most one of the one-, two- and three-digit readings can fit.
const INFO2 = new Int16Array(100);
const INFO3 = new Int16Array(1000);
for (const row of ROWS) {
  let packed = row[1] << 12;
  for (let k = 2; k < row.length; k++) packed |= 1 << row[k];
  if (row[0] >= 100) INFO3[row[0]] = packed;
  else if (row[0] >= 10) INFO2[row[0]] = packed;
}

// Is buf[p..e) exactly an extension: a marker (x, ext, ext.,
// extension or #, letters in any case), then spaces or tabs, then
// 1 to 6 digits, then spaces or tabs, then the end of the line?
// Letter tests use (byte | 32), which folds A-Z onto a-z and maps
// no other byte onto a letter.
function isExtension(buf, p, e) {
  let q;
  if (buf[p] === 35) {
    q = p + 1; // #
  } else if ((buf[p] | 32) === 120) {
    q = p + 1; // x
  } else if ((buf[p] | 32) === 101) {
    // e: the marker must continue "xt".
    if (p + 2 >= e || (buf[p + 1] | 32) !== 120 || (buf[p + 2] | 32) !== 116) {
      return false;
    }
    q = p + 3; // ext
    if (q < e && buf[q] === 46) {
      q++; // ext.
    } else if (q < e && (buf[q] | 32) === 101) {
      // extension: "ext" must continue "ension".
      if (q + 6 > e) return false;
      if (
        (buf[q + 1] | 32) !== 110 || // n
        (buf[q + 2] | 32) !== 115 || // s
        (buf[q + 3] | 32) !== 105 || // i
        (buf[q + 4] | 32) !== 111 || // o
        (buf[q + 5] | 32) !== 110 // n
      ) {
        return false;
      }
      q += 6;
    }
  } else {
    return false;
  }
  while (q < e && (buf[q] === 32 || buf[q] === 9)) q++;
  let count = 0;
  while (q < e && buf[q] >= 48 && buf[q] <= 57) {
    q++;
    count++;
  }
  if (count < 1 || count > 6) return false;
  while (q < e && (buf[q] === 32 || buf[q] === 9)) q++;
  return q === e;
}

const inDir = process.env.MAKEFUN_INPUT_DIR || "/input";
const outDir = process.env.MAKEFUN_OUTPUT_DIR || "/output";
const name = readdirSync(inDir)[0];
const buf = readFileSync(inDir + "/" + name);
const n = buf.length;

// Answers are at most 16 bytes a line ("+" and up to 14 digits and
// LF, or "INVALID" and LF). The buffer starts at twice the input
// size and grows if a test of mostly empty lines ever needs more.
let out = Buffer.allocUnsafe(n * 2 + 64);
let op = 0;

const digits = new Uint8Array(64);
let i = 0;

while (i < n) {
  let cnt = 0; // digits collected for this line
  let plus = 0;
  let invalid = false;

  // Scan one line. The scan stops with i on the line's LF (or at the
  // end of the input), or on the byte that settled the line as
  // INVALID; the LF is consumed after the scan.
  scan: while (i < n) {
    const b = buf[i];
    if (b >= 48 && b <= 57) {
      digits[cnt] = b - 48;
      cnt++;
      // No valid line holds more than 17 digits: an 011 prefix, a
      // two-digit code, a trunk 0 and an 11-digit national number.
      if (cnt > 17) {
        invalid = true;
        break scan;
      }
      i++;
    } else if (b === 10) {
      break scan; // LF: end of line
    } else if (b === 13) {
      // CR is only the first half of a CR LF line end.
      if (i + 1 < n && buf[i + 1] === 10) {
        i++; // leave i on the LF
        break scan;
      }
      if (i + 1 >= n) {
        i = n;
        break scan;
      }
      invalid = true;
      break scan;
    } else {
      const cls = CLS[b];
      if (cls === 1) {
        i++; // noise
      } else if (cls === 2) {
        // A second +, or a + with a digit before it, is INVALID.
        if (plus || cnt > 0) {
          invalid = true;
          break scan;
        }
        plus = 1;
        i++;
      } else if (cls === 3) {
        // First letter or #: the tail to the end of the line must
        // be an extension, and a good one is dropped.
        let j = i;
        while (j < n && buf[j] !== 10) j++;
        let e = j;
        if (e > i && buf[e - 1] === 13) e--; // CR of a CR LF end
        if (!isExtension(buf, i, e)) invalid = true;
        i = j; // on the LF, or at the end of the input
        break scan;
      } else {
        invalid = true;
        break scan;
      }
    }
  }

  // Move past the rest of the line and its LF. A trailing LF ends
  // the last line; it does not start another one, because the outer
  // loop then sees i === n. An empty line reaches here with cnt 0.
  if (invalid) {
    while (i < n && buf[i] !== 10) i++;
  }
  if (i < n) i++;

  if (op + 16 > out.length) {
    const bigger = Buffer.allocUnsafe(out.length * 2 + 64);
    out.copy(bigger, 0, 0, op);
    out = bigger;
  }

  if (invalid || cnt === 0) {
    out[op] = 73; // I
    out[op + 1] = 78; // N
    out[op + 2] = 86; // V
    out[op + 3] = 65; // A
    out[op + 4] = 76; // L
    out[op + 5] = 73; // I
    out[op + 6] = 68; // D
    out[op + 7] = 10;
    op += 8;
    continue;
  }

  // Step 3, the international prefix, first case that fits. start
  // is where the calling code begins in digits.
  let start = 0;
  if (!plus) {
    if (digits[0] === 0) {
      if (cnt >= 2 && digits[1] === 0) {
        start = 2; // 00
      } else if (cnt >= 3 && digits[1] === 1 && digits[2] === 1) {
        start = 3; // 011
      } else {
        start = -1; // a trunk 0 naming no country
      }
    } else if (cnt === 10 && digits[0] >= 2) {
      // Ten digits beginning 2 to 9 with no prefix are a North
      // American national number, whatever code they begin with.
      out[op] = 43; // +
      out[op + 1] = 49; // 1
      for (let k = 0; k < 10; k++) out[op + 2 + k] = digits[k] + 48;
      out[op + 12] = 10;
      op += 13;
      continue;
    }
  }

  // Step 4, the calling code.
  let code = 0;
  let codeLen = 0;
  let packed = 0;
  if (start >= 0 && start < cnt) {
    if (digits[start] === 1) {
      code = 1;
      codeLen = 1;
      packed = 1 << 10; // no trunk prefix, national length 10
    } else if (start + 1 < cnt) {
      const two = digits[start] * 10 + digits[start + 1];
      packed = INFO2[two];
      if (packed) {
        code = two;
        codeLen = 2;
      } else if (start + 2 < cnt) {
        const three = two * 10 + digits[start + 2];
        packed = INFO3[three];
        if (packed) {
          code = three;
          codeLen = 3;
        }
      }
    }
  }

  if (!packed) {
    out[op] = 73;
    out[op + 1] = 78;
    out[op + 2] = 86;
    out[op + 3] = 65;
    out[op + 4] = 76;
    out[op + 5] = 73;
    out[op + 6] = 68;
    out[op + 7] = 10;
    op += 8;
    continue;
  }

  // Step 5, the trunk prefix: drop exactly one leading 0 of the
  // national part where the table gives trunk prefix 0.
  let nat = start + codeLen;
  if ((packed & 4096) !== 0 && nat < cnt && digits[nat] === 0) nat++;

  // Step 6, the national number: an allowed length (a set, not a
  // range), not beginning with 0 except under +39, and beginning
  // 2 to 9 under +1.
  const natLen = cnt - nat;
  if (
    natLen > 11 ||
    ((packed >> natLen) & 1) === 0 ||
    (digits[nat] === 0 && code !== 39) ||
    (code === 1 && digits[nat] < 2)
  ) {
    out[op] = 73;
    out[op + 1] = 78;
    out[op + 2] = 86;
    out[op + 3] = 65;
    out[op + 4] = 76;
    out[op + 5] = 73;
    out[op + 6] = 68;
    out[op + 7] = 10;
    op += 8;
    continue;
  }

  // Step 7, the answer: +, the calling code, the national number.
  // The two runs of digits differ only where a trunk 0 was dropped.
  out[op++] = 43; // +
  for (let k = start; k < start + codeLen; k++) out[op++] = digits[k] + 48;
  for (let k = nat; k < cnt; k++) out[op++] = digits[k] + 48;
  out[op++] = 10;
}

const id = name.endsWith(".in") ? name.slice(0, -3) : name;
writeFileSync(outDir + "/" + id + ".out", out.subarray(0, op));
