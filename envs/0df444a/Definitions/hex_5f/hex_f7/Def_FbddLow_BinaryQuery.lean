-- Prove2me | Definitions.hex_5f.hex_f7.Def_FbddLow_BinaryQuery
-- name    : FbddLow_BinaryQuery
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-17T03:01:43.795514+00:00
-- url     : https://prove2.me/theorems/5ff7ff7e-0e87-5c3d-8ace-842c261b8d76
-- title:
--   Bit-table comparison and degree scan
-- statement:
--   `diffCellTrace` compares the Boolean values read from the left and right memo tables at the supplied roots, degree, and residue, returning whether they differ. `scanDegreeBitTrace` short-circuits over the prepared residue wires and returns true if any such cell differs. `buildAndScanBitTrace` first constructs the requested layers of both bit-node tables and then scans the query degree. Its count is the explicit trace-model count; wire preparation and graph decoding are excluded, and it is not standard bit-machine complexity.
-- source:
--   Original P10 low-degree sparse-FBDD formalization, building on https://prove2.me/theorems/20163dc8-d2cd-579a-b18b-60bef95cdf78 and https://prove2.me/theorems/88f574f3-76c7-5e41-b67c-09c52c6a92a6 .

import Definitions.hex_53.hex_0f.Def_FbddLow_BinaryGrid

@[expose] public section

namespace FbddLow.BinaryStorage

/-- Compare one degree/residue cell in two bit tables. -/
def diffCellTrace (left right : List (List (List Bool)))
    (rootL rootR degree residue : List Bool) : Bool × ℕ :=
  let l := getMemoBitTrace left rootL degree residue
  let r := getMemoBitTrace right rootR degree residue
  (l.1 != r.1, l.2 + r.2 + 1)





/-- Short-circuiting Boolean search with actual callback costs. -/
def anyBitTrace {α : Type} (f : α → Bool × ℕ) : List α → Bool × ℕ
  | [] => (false, 1)
  | x :: xs =>
      let head := f x
      if head.1 then (true, head.2 + 1)
      else let tail := anyBitTrace f xs; (tail.1, head.2 + tail.2 + 1)





/-- Scan one degree across the already prepared residue streams. -/
def scanDegreeBitTrace (left right : List (List (List Bool)))
    (rootL rootR degree : List Bool) (residues : List ResidueWire) : Bool × ℕ :=
  anyBitTrace (fun r => diffCellTrace left right rootL rootR degree r.1) residues



def diffCellBitCostBound (n s m d p : ℕ) : ℕ :=
  8 * (n + s + m + d + p + 10)





/-- Build both tables from their bit-wire inputs and query one degree. Wire
preparation and graph decoding remain separate from this trace. -/
def buildAndScanBitTrace (nodesL nodesR : List BitNode) (zero : List Bool)
    (degrees : List (List Bool)) (p : List Bool) (residues : List ResidueWire)
    (rootL rootR degree : List Bool) (tL tR : ℕ) : Bool × ℕ :=
  let left := rawLayersTrace nodesL zero degrees p residues tL
  let right := rawLayersTrace nodesR zero degrees p residues tR
  let query := scanDegreeBitTrace left.1 right.1 rootL rootR degree residues
  (query.1, left.2 + right.2 + query.2 + 1)















end FbddLow.BinaryStorage


