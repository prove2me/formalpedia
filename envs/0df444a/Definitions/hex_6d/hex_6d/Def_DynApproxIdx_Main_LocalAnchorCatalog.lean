-- Prove2me | Definitions.hex_6d.hex_6d.Def_DynApproxIdx_Main_LocalAnchorCatalog
-- name    : DynApproxIdx_Main_LocalAnchorCatalog
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T18:22:28.948379+00:00
-- url     : https://prove2.me/theorems/6d6dd505-6fcb-5074-a03a-db2b6a495cf6
-- title:
--   Run-based anchor catalogue and local update chunks
-- statement:
--   The bounded first and last child offsets of a run, the paired context words of each retained child, and their ordered catalogue grouped by physical run node. Overlapping edge bands are emitted once.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 7 and 9, in particular Lemmas 7.10 to 7.13 and the maintenance of the dynamic fixed-scale anchor catalog.

import Definitions.hex_59.hex_e6.Def_DynApproxIdx_Main_NativeRunContext
import Definitions.hex_1d.hex_06.Def_DynApproxIdx_Main_ParseEditLocality

namespace DynApproxIdx.Main.AnchorCatalog

abbrev Row := ParseSymbol × ℕ
abbrev Rows := List Row
abbrev TokenWord := List ParseSymbol
abbrev Entry := ℕ × List ℕ × List ℕ

/-- All edge offsets of one maximal run, without repeating the overlapping part
or scanning a long run. At most twice the prescribed edge width is generated. -/
def offsets (n radius : ℕ) :=
  let f:=min n (radius+1)
  let l:=min (n-f) (radius+1)
  List.range f++(List.range l).map (n-l+·)

def expand (rows : Rows) : TokenWord := rows.flatMap (fun p => List.replicate p.2 p.1)

def takeLast (xs : Rows) (r : ℕ) := (xs.reverse.take r).reverse

/-- The order-independent identity of a retained occurrence is its run node
together with its child offset. The two words are uncopied substring values. -/
def rowEntries (alpha reach : ℕ) (left : Rows) (row : Row) (right : Rows) : List Entry :=
  (offsets row.2 alpha).map (fun i =>
    (i,fragmentSpelling (expand (takeLast left reach) ++ List.replicate (i+1) row.1),
       fragmentSpelling (List.replicate (row.2-(i+1)) row.1 ++ expand (right.take reach))))

/-- Visit the supplied consecutive runs, keeping the correct full left and
right context even if the remaining suffix belongs to another chunk. -/
def chunk (alpha reach : ℕ) (past : Rows) : Rows → Rows → List Entry
  | [],_ => []
  | x::xs,future =>
    rowEntries alpha reach past x (xs++future) ++ chunk alpha reach (past++[x]) xs future

def catalog (s : TokenWord) (alpha reach : ℕ) := chunk alpha reach [] (parseRuns s) []

end DynApproxIdx.Main.AnchorCatalog


