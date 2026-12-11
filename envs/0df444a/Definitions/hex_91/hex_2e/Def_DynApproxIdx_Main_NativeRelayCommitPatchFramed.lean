-- Prove2me | Definitions.hex_91.hex_2e.Def_DynApproxIdx_Main_NativeRelayCommitPatchFramed
-- name    : DynApproxIdx_Main_NativeRelayCommitPatchFramed
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T11:20:21.61623+00:00
-- url     : https://prove2.me/theorems/912ee499-0139-5f1b-94d1-48da866e861b
-- title:
--   Relay and commit of an edit patch with the frame of the state before the commit
-- statement:
--   The relay and commit of an edit patch as in the accepted relay-commit result, where additionally the state on which the row commit runs agrees with the input outside the relay registers, the two destination buffers and the width cells of the emitted names.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_8f.hex_53.Def_DynApproxIdx_Main_NativeRelayCommitPatch

namespace DynApproxIdx.Main.NativeRelayCommitPatchFramed
open NativeRelayCommitPatch

open DynBrooks RangeTree.RAM FixedScaleController DirectoryParseRepair NativePatchWindowLoad DualPatchFringes
open NativeMeasuredSplice MeasuredSequence NativeNumericFormation NativeReplacementTree NativePatchRelay NativeRelayLoadedPatch NativeRelayPatchPair
open NativeNumericBatch NativeInternedParsePass NumericParsePass OrderedNameTable

/-- `NativeRelayCommitPatch.Spec`, additionally stating that the state before the commit agrees with the input outside the
relay registers, the two destination buffers and the new width cells. -/
def Spec := ∀ (mode : Pass) (a : Arena) (j H D top U q : ℕ) (row : PassRow) (x : Table) (i n : ℕ)
    (inputW : ℕ→ℕ) (inputSide : ℕ→Bool) (rs : List NativeReplacementTree.Row) (old : Finset ℕ) (rank removed start added : ℕ)
    (oldSrc oldDst newSrc newDst bits : ℕ) (w : ℕ→ℕ) (side : ℕ→Bool) (t : Table) (oldRows newRows : List Item)
    (L L' L'' symbols more : List ParseSymbol) (s : NatState),
  let x':=splice orderOps x i n (build inputW inputSide rs)
  let beforeLimit:=NativeRelayCommitPatch.keepFrom a top H
  let oldIDs:=(pack t oldRows).1
  let newIDs:=(pack (pack t oldRows).2 newRows).1
  Ready a.R U oldSrc oldDst bits .old w side t oldRows L L' symbols s →
  Continue a.R U oldDst newSrc newDst bits w side t oldRows newRows L' L'' more s →
  beforeLimit ≤ oldDst → beforeLimit ≤ newDst → beforeLimit ≤ widths U →
  (∀u:NatState,wordsAt u.mem oldDst (source (spelling L') side oldIDs) →
    wordsAt u.mem newDst (source (spelling L'') side newIDs) → widthPlane (widths U) u.mem L'' →
    (∀j,j∉NativeRelayLoadedPatch.changed → (j < oldDst ∨ oldDst+3*oldRows.length ≤ j) →
      (j < newDst ∨ newDst+3*newRows.length ≤ j) → (∀id∈oldIDs,j≠widths U+id) → (∀id∈newIDs,j≠widths U+id) → u.mem j=s.mem j) →
    NativeRelayCommitPatch.PrepareCommit mode a j H D top U q row x i n inputW inputSide rs old rank removed start added u) →
  (NativeRelayCommitPatch.program mode).room ∧
  ∃ (cost words : ℕ) (u v d : NatState) (done : Finset ℕ),
    cost ≤ 10*(oldRows.length+newRows.length)+20+190000*(3*H+4)^4 ∧ words ≤ NativeRelayCommitPatch.charge H ∧ BEval a.R (NativeRelayCommitPatch.program mode) s cost d ∧
    DirectoryParseRepair.Output mode a j H D top words row x' old done u v ∧
    (∀j,j∉NativeRelayLoadedPatch.changed → (j < oldDst ∨ oldDst+3*oldRows.length ≤ j) →
      (j < newDst ∨ newDst+3*newRows.length ≤ j) → (∀id∈oldIDs,j≠widths U+id) → (∀id∈newIDs,j≠widths U+id) → u.mem j=s.mem j) ∧
    d.mem passCell=j+1 ∧ d.mem (header+8)=top+words ∧ d.mem (header+4)=D ∧ d.mem (header+5)=H ∧
    d.mem cutCell=rank ∧ d.mem removeCell=removed ∧ d.mem arrayCell=start ∧ d.mem lengthCell=added ∧
    (∀i,i≠cutCell → i≠removeCell → i≠arrayCell → i≠lengthCell → d.mem i=v.mem i) ∧
    (∀l r,l<H → rowAt v.mem D l r → rowAt d.mem D l r) ∧
    wordsAt d.mem oldDst (source (spelling L') side oldIDs) ∧ wordsAt d.mem newDst (source (spelling L'') side newIDs) ∧
    widthPlane (widths U) d.mem L'' ∧ d.input=s.input ∧ d.output=s.output ∧
    ∀i,beforeLimit ≤ i → (i < oldDst ∨ oldDst+3*oldRows.length ≤ i) → (i < newDst ∨ newDst+3*newRows.length ≤ i) →
      (∀id∈oldIDs,i≠widths U+id) → (∀id∈newIDs,i≠widths U+id) → d.mem i=s.mem i
end DynApproxIdx.Main.NativeRelayCommitPatchFramed


