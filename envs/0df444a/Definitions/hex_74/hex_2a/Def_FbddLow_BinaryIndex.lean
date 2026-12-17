-- Prove2me | Definitions.hex_74.hex_2a.Def_FbddLow_BinaryIndex
-- name    : FbddLow_BinaryIndex
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-17T02:09:39.362301+00:00
-- url     : https://prove2.me/theorems/742a90ee-0943-5f1c-bb15-f9eff2593ab4
-- title:
--   Binary-to-one-hot index conversion
-- statement:
--   `doubleIndexTrace` doubles a one-hot index and incorporates one Boolean digit, constructing the resulting stream while charging visited bits. `bitsToIndexTrace` recursively consumes little-endian binary bits and returns the corresponding one-hot index together with the accumulated explicit trace count. The count is not standard bit-machine complexity.
-- source:
--   Original P10 low-degree sparse-FBDD formalization, building on https://prove2.me/theorems/20163dc8-d2cd-579a-b18b-60bef95cdf78 and https://prove2.me/theorems/88f574f3-76c7-5e41-b67c-09c52c6a92a6 .

import Definitions.hex_af.hex_5a.Def_FbddLow_BinaryMemo

@[expose] public section

namespace FbddLow.BinaryStorage

open FbddLow.BinaryOps

/-- Double a one-hot index and append one low-order binary digit. The input
is scanned once and the result is built directly as a Boolean stream. -/
def doubleIndexTrace : List Bool → Bool → List Bool × ℕ
  | [], bit => (if bit then [false, true] else [true], 1)
  | true :: _, bit => (if bit then [false, true] else [true], 1)
  | false :: xs, bit =>
      let rest := doubleIndexTrace xs bit
      (false :: false :: rest.1, rest.2 + 2)





/-- Convert little-endian binary bits into a one-hot index. The recursive
work builds actual streams rather than computing an abstract numeric cost. -/
def bitsToIndexTrace : List Bool → List Bool × ℕ
  | [] => ([true], 1)
  | bit :: bs =>
      let high := bitsToIndexTrace bs
      let index := doubleIndexTrace high.1 bit
      (index.1, high.2 + index.2 + 1)










end FbddLow.BinaryStorage


