-- Prove2me | Definitions.hex_8f.hex_53.Def_DynApproxIdx_Main_NativeRelayCommitPatch
-- name    : DynApproxIdx_Main_NativeRelayCommitPatch
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:28:38.169948+00:00
-- url     : https://prove2.me/theorems/8f536bb1-dd49-5ff0-9d0d-4d4e29492c9b
-- title:
--   Relay both parent windows and commit the edited measured row
-- statement:
--   The native program relays the old and new parent outputs, commits the current measured row, and publishes the next patch. Both compact spans and the complete width plane survive the row commit under its stated arena separation.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Native fixed-scale parse patch controller.

import Definitions.hex_86.hex_a1.Def_DynApproxIdx_Main_NativeCommitAndAdvanceEditPatch
import Definitions.hex_d5.hex_8d.Def_DynApproxIdx_Main_NativeRelayPatchPair

namespace DynApproxIdx.Main.NativeRelayCommitPatch
open DynBrooks RangeTree.RAM FixedScaleController DirectoryParseRepair NativePatchWindowLoad DualPatchFringes
open NativeMeasuredSplice MeasuredSequence NativeNumericFormation NativeReplacementTree NativePatchRelay NativeRelayLoadedPatch NativeRelayPatchPair
open NativeNumericBatch NativeInternedParsePass NumericParsePass OrderedNameTable

def charge (H : ℕ) := 2220*(3*H+4)^3
def keepFrom (a : Arena) (top H : ℕ) :=
  max (top+charge H) (max (MeasuredSpliceCompanion.base a.C (top+charge H)) (a.jobs+charge H))
def program (mode : Pass) := Cmd.seq NativeRelayPatchPair.program (NativeCommitAndAdvanceEditPatch.program mode)

def PrepareCommit (mode : Pass) (a : Arena) (j H D top U q : ℕ) (row : PassRow) (x : Table) (i n : ℕ)
    (width : ℕ→ℕ) (side : ℕ→Bool) (rs : List NativeReplacementTree.Row) (old : Finset ℕ) (rank removed start added : ℕ) (s : NatState) :=
  DirectoryParseRepair.Input mode a j H D top U q row x i n width side rs old s ∧ rs.length ≤ 2*H+1 ∧
  159 < a.R ∧ rank < a.R ∧ removed < a.R ∧ start < a.R ∧ added < a.R ∧
  s.mem savedOrigin=rank ∧ s.mem (startField .old+1)=removed ∧ s.mem (startField .new)=start ∧ s.mem (startField .new+1)=added

def Spec := ∀ (mode : Pass) (a : Arena) (j H D top U q : ℕ) (row : PassRow) (x : Table) (i n : ℕ)
    (inputW : ℕ→ℕ) (inputSide : ℕ→Bool) (rs : List NativeReplacementTree.Row) (old : Finset ℕ) (rank removed start added : ℕ)
    (oldSrc oldDst newSrc newDst bits : ℕ) (w : ℕ→ℕ) (side : ℕ→Bool) (t : Table) (oldRows newRows : List Item)
    (L L' L'' symbols more : List ParseSymbol) (s : NatState),
  let x':=splice orderOps x i n (build inputW inputSide rs)
  let beforeLimit:=keepFrom a top H
  let oldIDs:=(pack t oldRows).1
  let newIDs:=(pack (pack t oldRows).2 newRows).1
  Ready a.R U oldSrc oldDst bits .old w side t oldRows L L' symbols s →
  Continue a.R U oldDst newSrc newDst bits w side t oldRows newRows L' L'' more s →
  beforeLimit ≤ oldDst → beforeLimit ≤ newDst → beforeLimit ≤ widths U →
  (∀u:NatState,wordsAt u.mem oldDst (source (spelling L') side oldIDs) →
    wordsAt u.mem newDst (source (spelling L'') side newIDs) → widthPlane (widths U) u.mem L'' →
    (∀j,j∉NativeRelayLoadedPatch.changed → (j < oldDst ∨ oldDst+3*oldRows.length ≤ j) →
      (j < newDst ∨ newDst+3*newRows.length ≤ j) → (∀id∈oldIDs,j≠widths U+id) → (∀id∈newIDs,j≠widths U+id) → u.mem j=s.mem j) →
    PrepareCommit mode a j H D top U q row x i n inputW inputSide rs old rank removed start added u) →
  (program mode).room ∧
  ∃ (cost words : ℕ) (u v d : NatState) (done : Finset ℕ),
    cost ≤ 10*(oldRows.length+newRows.length)+20+190000*(3*H+4)^4 ∧ words ≤ charge H ∧ BEval a.R (program mode) s cost d ∧
    DirectoryParseRepair.Output mode a j H D top words row x' old done u v ∧
    d.mem passCell=j+1 ∧ d.mem (header+8)=top+words ∧ d.mem (header+4)=D ∧ d.mem (header+5)=H ∧
    d.mem cutCell=rank ∧ d.mem removeCell=removed ∧ d.mem arrayCell=start ∧ d.mem lengthCell=added ∧
    (∀i,i≠cutCell → i≠removeCell → i≠arrayCell → i≠lengthCell → d.mem i=v.mem i) ∧
    (∀l r,l<H → rowAt v.mem D l r → rowAt d.mem D l r) ∧
    wordsAt d.mem oldDst (source (spelling L') side oldIDs) ∧ wordsAt d.mem newDst (source (spelling L'') side newIDs) ∧
    widthPlane (widths U) d.mem L'' ∧ d.input=s.input ∧ d.output=s.output ∧
    ∀i,beforeLimit ≤ i → (i < oldDst ∨ oldDst+3*oldRows.length ≤ i) → (i < newDst ∨ newDst+3*newRows.length ≤ i) →
      (∀id∈oldIDs,i≠widths U+id) → (∀id∈newIDs,i≠widths U+id) → d.mem i=s.mem i
end DynApproxIdx.Main.NativeRelayCommitPatch


