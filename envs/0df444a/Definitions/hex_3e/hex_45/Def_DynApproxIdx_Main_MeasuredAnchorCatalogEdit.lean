-- Prove2me | Definitions.hex_3e.hex_45.Def_DynApproxIdx_Main_MeasuredAnchorCatalogEdit
-- name    : DynApproxIdx_Main_MeasuredAnchorCatalogEdit
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T18:39:01.476803+00:00
-- url     : https://prove2.me/theorems/3e45fae7-17b8-5b82-ad5f-d2a130c7d493
-- title:
--   Measured anchor-catalogue edits and index splicing
-- statement:
--   Compute the precise run-row change at a requested level of a global shared parse after a valid text insertion or deletion, persistently splice the numeric tree, and emit the affected dictionary substring references.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_64.hex_b9.Def_DynApproxIdx_Main_AnchorPatchCoordinates
import Definitions.hex_ed.hex_94.Def_DynApproxIdx_Main_SubstringAnchorIndex
import Definitions.hex_61.hex_55.Def_DynApproxIdx_Main_LocalParseSplice
import Definitions.hex_8c.hex_46.Def_DynApproxIdx_Main_Index

namespace DynApproxIdx.Main.MeasuredAnchorCatalogEdit
open MeasuredSequence LocalParseSplice IndexedAnchorRows AnchorPatchCoordinates SubstringAnchorIndex

/-- Deletion reads the actual old base token from the suffix summary obtained
by one split of the maintained initial-layer tree. -/
def initial (layers : List Layer) : Op → Patch
  | .ins i x => ⟨i,[],[.letter x]⟩
  | .del i =>
    let before:=match layers with
      | [] => []
      | (op,t)::_ => (MeasuredParseEndpoints.get ((divide (MeasuredParseEndpoints.ops op) t i).2)).first.toList
    ⟨i,before,[]⟩
  | .qry _ _ => ⟨0,[],[]⟩

def replace (tree : RowSeq) (first oldCount : ℕ) (rows : List NumericRow) : RowSeq×ℕ :=
  let ab:=divide operations tree first
  let cd:=divide operations ab.2 oldCount
  let new:=attach false none rows
  let left:=cat operations ab.1 new.1
  (cat operations left cd.2,
   readSplit tree first+readSplit ab.2 oldCount+new.2+joinCost ab.1 new.1+joinCost left cd.2)

structure Result where
  layers : List Layer
  tree : RowSeq
  patch : Patch
  removed : List Span
  inserted : List Span
  indexCost : ℕ
  oldCost : ℕ
  newCost : ℕ

/-- Run the real edit through the measured shared parse and one extra run
pass. Splice its exact final patch into the persistent numeric run index,
then emit the dictionary deletions and insertions from the two versions. -/
def step (layers : List Layer) (o : Op) (tree : RowSeq) (width : ParseSymbol→ℕ)
    (alpha reach : ℕ) : Result :=
  let z:=update layers (initial layers o)
  let p:=z.2
  let new:=p.new.map (fun x=>encodeRow width (SubstringFringeView.decode x))
  let t:=replace tree p.start p.old.length new
  let old:=band tree p.start p.old.length alpha reach
  let next:=band t.1 p.start p.new.length alpha reach
  ⟨z.1,t.1,p,old.1,next.1,t.2,old.2,next.2⟩

end DynApproxIdx.Main.MeasuredAnchorCatalogEdit


