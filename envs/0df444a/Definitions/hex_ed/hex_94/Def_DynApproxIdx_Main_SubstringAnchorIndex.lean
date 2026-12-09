-- Prove2me | Definitions.hex_ed.hex_94.Def_DynApproxIdx_Main_SubstringAnchorIndex
-- name    : DynApproxIdx_Main_SubstringAnchorIndex
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T18:26:54.761138+00:00
-- url     : https://prove2.me/theorems/ed945a47-41da-5fde-b01f-1725ef25066c
-- title:
--   Persistent index of the boundary anchors of arbitrary text fragments
-- statement:
--   Cut out the shared run interval of the pertinent whole-text layer, join its two small fringes and read its selected edge rows through balanced 2–3 trees.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_fc.hex_0c.Def_DynApproxIdx_Main_IndexedAnchorRows
import Definitions.hex_1a.hex_dd.Def_DynApproxIdx_Main_SubstringFringeView

namespace DynApproxIdx.Main.SubstringAnchorIndex
open MeasuredSequence IndexedAnchorRows SubstringFringeView IndexedFragmentKeys

def readSplit (s : RowSeq) (i : ℕ) := ((s.map (fun t => splitCost operations t i)).getD 0)

def subrows (s : RowSeq) (first stop : ℕ) : RowSeq × ℕ :=
  let rest:=(divide operations s first).2
  ((divide operations rest (stop-first)).1,readSplit s first+readSplit rest (stop-first))

/-- Insert each fringe leaf using one 2–3 tree spine concatenation.
A right fringe is supplied in reverse order. -/
def attach (right : Bool) (tree : RowSeq) : List NumericRow → RowSeq × ℕ
  | [] => (tree,0)
  | x::xs =>
    let z:=attach right tree xs
    let leaf:=some (tip operations x)
    if right then (cat operations z.1 leaf,z.2+joinCost z.1 leaf)
    else (cat operations leaf z.1,z.2+joinCost leaf z.1)

def encodeRow (width : ParseSymbol → ℕ) (r : ParseRunRow) : NumericRow := (r.2,width r.1)

/-- Cut out the shared rows of the persistent global tree and join the two
small materialized fringes. The counter charges all split and join spine nodes. -/
def materialize (s : RowSeq) (view : RowView) (width : ParseSymbol→ℕ) : RowSeq × ℕ :=
  let z:=subrows s view.first view.stop
  let a:=attach false z.1 (view.left.map (encodeRow width))
  let b:=attach true a.1 ((view.right.map (encodeRow width)).reverse)
  (b.1,z.2+a.2+b.2)

/-- Query a prepared global-layer index. Only the two fringe buffers,
public endpoint arrays, and balanced rank/measure trees are traversed. -/
def edgeQuery (s : RowSeq) (rows : List IndexedFragmentKeys.Row) (runRow : IndexedFragmentKeys.Row)
    (passes : List FragmentPass) (width : ParseSymbol→ℕ) (l r a reach : ℕ) : List ℕ × ℕ × ℕ × ℕ :=
  let z:=walk (start l r) passes rows
  let v:=rowView runRow z.1
  let t:=materialize s v width
  let result:=select t.1 passes.length a reach
  (result.1,z.2+z.1.fringe+4,t.2,result.2)

end DynApproxIdx.Main.SubstringAnchorIndex


