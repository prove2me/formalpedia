-- Prove2me | Definitions.hex_af.hex_5a.Def_FbddLow_BinaryMemo
-- name    : FbddLow_BinaryMemo
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-17T02:03:55.90367+00:00
-- url     : https://prove2.me/theorems/af5a58c9-809b-538c-9b34-d0a7b8c8f397
-- title:
--   Boolean memo-table representation and list lookup
-- statement:
--   `planeBits` and `tableBits` represent an F₂ memo plane and layer as nested Boolean lists by applying `fieldToBit` to each entry; these conversions assert no conversion cost. `getMemoBitTrace` reads plane, row, and cell from explicitly stored lists using one-hot index streams. `oneHotIndexTrace` constructs an index with one true bit after i false bits, and `zeroBits` represents a finite variable set by its Boolean membership vector. The lookup count is list-node actions in this explicit model, not Lean array cost or standard bit-machine complexity.
-- source:
--   Original P10 low-degree sparse-FBDD formalization, building on https://prove2.me/theorems/20163dc8-d2cd-579a-b18b-60bef95cdf78 and https://prove2.me/theorems/88f574f3-76c7-5e41-b67c-09c52c6a92a6 .

import Definitions.hex_f6.hex_c0.Def_FbddLow_BinaryField
import Definitions.hex_ab.hex_52.Def_FbddLow_InstrumentedScan

@[expose] public section

namespace FbddLow.BinaryStorage

/-- The bit-stream representation of an F₂ memo plane and layer. The mapping
is used as a refinement relation; no conversion cost is asserted here. -/
def planeBits (plane : Array (Array SparseBDD.F)) : List (List Bool) :=
  plane.toList.map rowBits

def tableBits (table : MemoLayer) : List (List (List Bool)) :=
  table.toList.map planeBits





/-- Three linked-list scans on explicitly stored Boolean data. Each index is
provided as a one-hot Boolean stream. The count is list-node actions, not a
claim about Lean Array's implementation. -/
def getMemoBitTrace (table : List (List (List Bool))) (j k r : List Bool) : Bool × ℕ :=
  let plane := readTrace table j
  let row := readTrace plane.1 k
  let cell := readTrace row.1 r
  (cell.1, plane.2 + row.2 + cell.2 + 3)

def oneHotIndex (i : ℕ) : List Bool := List.replicate i false ++ [true]

/-- Generate a one-hot index by emitting one bit per recursive step. -/
def oneHotIndexTrace : ℕ → List Bool × ℕ
  | 0 => ([true], 1)
  | i + 1 =>
      let rest := oneHotIndexTrace i
      (false :: rest.1, rest.2 + 1)











/-- Represent a set of variables as a Boolean membership vector. -/
def zeroBits {n : ℕ} (Z : Finset (Fin n)) : List Bool :=
  List.ofFn fun i : Fin n => decide (i ∈ Z)


















end FbddLow.BinaryStorage


