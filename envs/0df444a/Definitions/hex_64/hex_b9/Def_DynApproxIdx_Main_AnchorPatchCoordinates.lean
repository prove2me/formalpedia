-- Prove2me | Definitions.hex_64.hex_b9.Def_DynApproxIdx_Main_AnchorPatchCoordinates
-- name    : DynApproxIdx_Main_AnchorPatchCoordinates
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T18:32:44.225466+00:00
-- url     : https://prove2.me/theorems/64b9ec28-6855-5286-b984-ea12e6679001
-- title:
--   Numeric anchor descriptors for concrete run-row patches
-- statement:
--   Enumerate only the maximal runs in a changed band and use three cached raw-coordinate paths per row to represent both context words by half-open text intervals.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_fc.hex_0c.Def_DynApproxIdx_Main_IndexedAnchorRows

namespace DynApproxIdx.Main.AnchorPatchCoordinates
open IndexedAnchorRows AnchorCatalog MeasuredSequence

structure Span where
  row : ℕ
  child : ℕ
  left : ℕ
  center : ℕ
  right : ℕ

/-- Raw-letter coordinate of a run-row boundary. A rank past the final run
uses the root's cached weight and does not descend the tree. -/
def origin (tree : RowSeq) (q : ℕ) : ℕ × ℕ :=
  if q<counted tree then
    let r:=read tree q
    (r.1.1,r.2)
  else ((tree.map Tree.measure).getD 0,1)

/-- Compute both dictionary substrings as references into the text, together
with the run ordinal and child offset used to identify the physical anchor. -/
def emit (tree : RowSeq) (q alpha reach : ℕ) : List Span × ℕ :=
  let p:=read tree q
  let L:=origin tree (q-reach)
  let R:=origin tree (q+1+reach)
  ((offsets p.1.2.1 alpha).map (fun j=>⟨q,j,L.1,p.1.1+(j+1)*p.1.2.2,R.1⟩),
   p.2+L.2+R.2)

def collect (tree : RowSeq) (alpha reach : ℕ) : ℕ → ℕ → List Span × ℕ
  | 0,_ => ([],0)
  | n+1,q =>
    let z:=emit tree q alpha reach
    let rest:=collect tree alpha reach n (q+1)
    (z.1++rest.1,z.2+rest.2)

/-- The affected rows of a concrete maximal-run replacement, enlarged by
the context radius at either end and clipped to the actual tree. -/
def band (tree : RowSeq) (start changed alpha reach : ℕ) :=
  let first:=start-reach
  let stop:=min (counted tree) (start+changed+reach)
  collect tree alpha reach (stop-first) first

def Span.entry (text : List ℕ) (s : Span) : Entry :=
  (s.child,PMEdits.Main.frag text s.left s.center,PMEdits.Main.frag text s.center s.right)

end DynApproxIdx.Main.AnchorPatchCoordinates


