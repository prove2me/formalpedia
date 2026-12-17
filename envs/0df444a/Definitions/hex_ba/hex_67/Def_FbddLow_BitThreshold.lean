-- Prove2me | Definitions.hex_ba.hex_67.Def_FbddLow_BitThreshold
-- name    : FbddLow_BitThreshold
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-17T06:48:41.388487+00:00
-- url     : https://prove2.me/theorems/ba677439-4a9c-5e1b-ac6e-5efe1949d982
-- title:
--   Capping a little-endian bit threshold
-- statement:
--   Compares the supplied little-endian Boolean stream with the wire encoding of n, selects the smaller value, converts that bounded stream to an index, and converts the index representation to a natural-number loop length. The counter combines the comparison, conservative length scans, conversion, and unary-length traces in the explicit model; it is not standard bit-machine complexity.
-- source:
--   Original P10 low-degree sparse-FBDD formalization, building on https://prove2.me/theorems/20163dc8-d2cd-579a-b18b-60bef95cdf78 and https://prove2.me/theorems/88f574f3-76c7-5e41-b67c-09c52c6a92a6 .

import Definitions.hex_97.hex_9f.Def_FbddLow_ClampedRawFlat

@[expose] public section

namespace FbddLow.BinaryStorage

open FbddLow.BinaryOps

/-- Select the smaller of two little-endian bit streams. The counter includes
comparison and conservative scans for their lengths. -/
def selectSmallerBitsTrace (a b : List Bool) : List Bool × ℕ :=
  let cmp := compareTrace (max a.length b.length) a b
  (if cmp.lt then a else b,
    cmp.cost + 4 * (a.length + b.length + 1) + 2)







/-- Read a binary threshold, cap it at n, and explicitly convert that bounded
value into the numeric loop representation. -/
def thresholdValueTrace (n : ℕ) (dBits : List Bool) : ℕ × ℕ :=
  let nBits := modulusWireTrace n
  let chosen := selectSmallerBitsTrace dBits nBits.1
  let index := bitsToIndexTrace chosen.1
  let count := unaryLengthTrace index.1.tail
  (count.1, nBits.2 + chosen.2 + index.2 + count.2 + 1)









end FbddLow.BinaryStorage


