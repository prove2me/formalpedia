-- Prove2me | Definitions.hex_fc.hex_0c.Def_DynApproxIdx_Main_IndexedAnchorRows
-- name    : DynApproxIdx_Main_IndexedAnchorRows
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T18:24:05.891432+00:00
-- url     : https://prove2.me/theorems/fc0cac8f-e0b5-5821-b58f-8887439de76a
-- title:
--   Indexed raw coordinates of a balanced tree of run rows
-- statement:
--   Read the physical row ordinal by descending a balanced measured tree and adding the raw widths of skipped subtrees.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_e8.hex_90.Def_DynApproxIdx_Main_ClippedAnchorEdges
import Definitions.hex_b7.hex_a3.Def_DynApproxIdx_Main_MeasuredSequence

namespace DynApproxIdx.Main.IndexedAnchorRows
open AnchorCatalog MeasuredSequence

/-- Arity and original-letter width of one run child. -/
abbrev NumericRow := ℕ × ℕ
abbrev RowTree := Tree NumericRow ℕ
abbrev RowSeq := Seq NumericRow ℕ
abbrev Reading := ℕ × NumericRow

def operations : Ops NumericRow ℕ := ⟨fun row => row.1*row.2,(·+·)⟩
def packed (r : Row) : NumericRow := (r.2,r.1.spell.length)
def weight (xs : List NumericRow) := (xs.map (fun x => x.1*x.2)).sum

def counted (s : RowSeq) : ℕ := (s.map MeasuredSequence.Tree.count).getD 0
def height (s : RowSeq) : ℕ := (s.map MeasuredSequence.Tree.height).getD 0

/-- Recover one run's original-letter boundary, arity and child width by
descending a single path. The second component counts the visited nodes. -/
def lookup (off rank : ℕ) : RowTree → Reading × ℕ
  | .leaf row _ => ((off,row),1)
  | .two _ _ _ a b =>
    let z:=if rank<a.count then lookup off rank a else lookup (off+a.measure) (rank-a.count) b
    (z.1,z.2+1)
  | .three _ _ _ a b c =>
    let z:=if rank<a.count then lookup off rank a
      else if rank<a.count+b.count then lookup (off+a.measure) (rank-a.count) b
      else lookup (off+a.measure+b.measure) (rank-(a.count+b.count)) c
    (z.1,z.2+1)

def read (s : RowSeq) (q : ℕ) : Reading × ℕ := (s.map (lookup 0 q)).getD ((0,0,0),0)

/-- Only the requested edge run ranks are read. The endpoints within a run
then follow by arithmetic, even if its arity or child spelling is very large. -/
def select (s : RowSeq) (depth alpha reach : ℕ) : List ℕ × ℕ :=
  let rows:=(offsets (counted s) (depth+reach)).map (read s)
  (rows.flatMap (fun x =>
    let origin:=x.1.1
    let row:=x.1.2
    (offsets row.1 alpha).map (fun d => origin+(d+1)*row.2)),
    (rows.map Prod.snd).sum)

end DynApproxIdx.Main.IndexedAnchorRows


