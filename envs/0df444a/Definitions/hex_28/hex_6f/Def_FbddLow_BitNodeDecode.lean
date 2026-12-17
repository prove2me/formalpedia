-- Prove2me | Definitions.hex_28.hex_6f.Def_FbddLow_BitNodeDecode
-- name    : FbddLow_BitNodeDecode
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-17T03:36:55.984871+00:00
-- url     : https://prove2.me/theorems/286f4823-058b-5fff-b857-1e4aac43f0d6
-- title:
--   Sequential decoding of encoded node records
-- statement:
--   Checks the widths of a node's variable and child fields, then decodes the three active one-hot fields of a test node into a SparseBDD operation; a non-test record becomes an output operation. It recursively applies this decoder to node lists and arrays. The trace counts the stated list scans, array/list conversions, and bounded representation charges, rather than standard bit-machine complexity.
-- source:
--   Original P10 low-degree sparse-FBDD formalization, building on https://prove2.me/theorems/20163dc8-d2cd-579a-b18b-60bef95cdf78 and https://prove2.me/theorems/88f574f3-76c7-5e41-b67c-09c52c6a92a6 .

import Definitions.hex_f3.hex_62.Def_FbddLow_BitOneHot

@[expose] public section

namespace FbddLow

/-- A uniform bound for the three list-based one-hot field decoders. -/
def bitNodeDecodeCost (n s : ℕ) : ℕ :=
  3 + ((3 * n + 13) * n + 2) + 2 * ((3 * s + 13) * s + 2)

/-- Decode all active node fields by sequential bit scans. -/
def decodeNodeBitsListTrace {n s : ℕ} (b : NodeBits n s) :
    Option (SparseBDD.Op n s) × ℕ :=
  if b.varBits.size = n ∧ b.low.size = s ∧ b.high.size = s then
    if b.isTest then
      let vi := decodeFinBitsListTrace (N := n) b.varBits
      let li := decodeFinBitsListTrace (N := s) b.low
      let ri := decodeFinBitsListTrace (N := s) b.high
      (do
        let i ← vi.1
        let l ← li.1
        let r ← ri.1
        pure (.test i l r),
        3 + vi.2 + li.2 + ri.2)
    else (some (.out b.outValue), 3)
  else (none, 3)





/-- Decode a node list without using the old Finset-based index decoder. -/
def decodeNodeListBitTrace {n s : ℕ} :
    List (NodeBits n s) → Option (List (SparseBDD.Op n s)) × ℕ
  | [] => (some [], 1)
  | b :: bs =>
      let head := decodeNodeBitsListTrace b
      let tail := decodeNodeListBitTrace bs
      (do
        let op ← head.1
        let ops ← tail.1
        pure (op :: ops),
        1 + head.2 + tail.2)





def decodeNodeArrayBitTrace {n s : ℕ} (xs : Array (NodeBits n s)) :
    Option (Array (SparseBDD.Op n s)) × ℕ :=
  let run := decodeNodeListBitTrace xs.toList
  (run.1.map List.toArray,
    xs.size + run.2 + (run.1.map List.length).getD 0)










end FbddLow


