-- Prove2me | Definitions.hex_1a.hex_dd.Def_DynApproxIdx_Main_SubstringFringeView
-- name    : DynApproxIdx_Main_SubstringFringeView
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T18:23:05.688011+00:00
-- url     : https://prove2.me/theorems/1add26bb-f8bc-59e2-93ca-8971ec51f9d3
-- title:
--   Two-fringe substring view under indexed compression passes
-- statement:
--   An exact substring-level representation by two compact fringe buffers and an interval in the corresponding whole-text parse.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_4c.hex_36.Def_DynApproxIdx_Main_IndexedFragmentKeys
import Definitions.hex_c7.hex_8e.Def_DynApproxIdx_Main_ParseBoundaryJoin

namespace DynApproxIdx.Main.SubstringFringeView
open IndexedFragmentKeys

structure View where
  left : List ParseSymbol
  first : ℕ
  stop : ℕ
  right : List ParseSymbol

def View.tokens (v : View) (global : List ParseSymbol) :=
  v.left ++ layerSlice global v.first v.stop ++ v.right

def View.fringe (v : View) := v.left.length + v.right.length

def start (l r : ℕ) : View := ⟨[],l,r,[]⟩

abbrev ReadEnd := ℕ → Option FragmentRow × ℕ

def arrayLeft (row : IndexedFragmentKeys.Row) (i : ℕ) :=
  (row.left[i]?.join,row.cuts.lower[i]?.getD 0)

def arrayRight (row : IndexedFragmentKeys.Row) (i : ℕ) :=
  (row.right[i]?.join,row.cuts.upper[i]?.getD 0)

/-- At most one positively counted run, regardless of its arity. -/
def compactRow : Option FragmentRow → List ParseRunRow
  | none => []
  | some (x,n) => if n=0 then [] else [(x,n)]

def mergeRows (a b : List ParseRunRow) := closeParseCursor (joinRunEnds a.reverse b)

/-- Run compression joins encoded rows. A half-compression endpoint
descriptor represents at most one previous-layer token. -/
def compress (op : FragmentPass) (a : List ParseSymbol) (L R : Option FragmentRow)
    (b : List ParseSymbol) : List ParseSymbol :=
  match op with
  | .runs =>
    let rows:=mergeRows (mergeRows (mergeRows (parseRuns a) (compactRow L)) (compactRow R)) (parseRuns b)
    rows.map (fun p => .power p.1 p.2)
  | .half side =>
    halfLevel side (a ++ (compactRow L).map Prod.fst ++ (compactRow R).map Prod.fst ++ b)

/-- Two endpoint accesses decide which interval of the next global layer can
be retained. Once the interval is exhausted, only the bounded buffer remains. -/
def advance (op : FragmentPass) (leftEnd rightEnd : ReadEnd) (v : View) : View :=
  let p:=leftEnd v.first
  let q:=rightEnd v.stop
  let L:=trim (v.stop-v.first) p.1
  let R:=trim (v.stop-v.first-arity L) q.1
  if p.2<q.2 then
    ⟨compress op v.left L none [],p.2,q.2,compress op [] none R v.right⟩
  else ⟨compress op v.left L R v.right,0,0,[]⟩

/-- Each layer records its four index scalars and the number of input fringe
tokens. The middle of a shared layer is never copied. -/
def walk (v : View) : List FragmentPass → List IndexedFragmentKeys.Row → View × ℕ
  | op::ops,row::rows =>
    let rest:=walk (advance op (arrayLeft row) (arrayRight row) v) ops rows
    (rest.1, v.fringe+4+rest.2)
  | _,_ => (v,0)

def sliceView (global : List ParseSymbol) (passes : List FragmentPass) (l r : ℕ) :=
  walk (start l r) passes (build global passes).rows

/-- The extra run pass indexes the substring's maximal runs using row ordinals
of the global run table. Both materialized lists have bounded total length. -/
def decode : ParseSymbol → ParseRunRow
  | .power x n => (x,n)
  | x => (x,1)

structure RowView where
  left : List ParseRunRow
  first : ℕ
  stop : ℕ
  right : List ParseRunRow

def RowView.rows (v : RowView) (global : List ParseRunRow) :=
  v.left ++ (global.drop v.first).take (v.stop-v.first) ++ v.right

def asRows (v : View) : RowView := ⟨v.left.map decode,v.first,v.stop,v.right.map decode⟩

def rowView (opRow : IndexedFragmentKeys.Row) (v : View) :=
  asRows (advance .runs (arrayLeft opRow) (arrayRight opRow) v)

end DynApproxIdx.Main.SubstringFringeView


