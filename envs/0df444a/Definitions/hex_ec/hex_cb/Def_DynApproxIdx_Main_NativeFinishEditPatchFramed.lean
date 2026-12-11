-- Prove2me | Definitions.hex_ec.hex_cb.Def_DynApproxIdx_Main_NativeFinishEditPatchFramed
-- name    : DynApproxIdx_Main_NativeFinishEditPatchFramed
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T11:23:08.945813+00:00
-- url     : https://prove2.me/theorems/eccbd546-4a47-5814-9335-339542d72ac7
-- title:
--   Finishing an edit patch with the frame of the state before the commit
-- statement:
--   The finishing step of an edit layer as in the accepted result, where additionally the state on which the row commit runs is related to the input: it agrees with an intermediate state on all cells outside the relay registers, destination buffers and new width cells, and that intermediate state agrees with the input on all protected cells of the side sampling.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_66.hex_31.Def_DynApproxIdx_Main_NativeFinishEditPatch

namespace DynApproxIdx.Main.NativeFinishEditPatchFramed
open DynBrooks RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativeAllQuerySides FixedScaleController DirectoryParseRepair NativePatchWindowLoad
open NativePermanentSideArguments NativeMeasuredSplice MeasuredSequence NativeNumericFormation NativeReplacementTree SubstringFringeView
open NativePatchRelay NativeRelayLoadedPatch NativeRelayPatchPair NativeNumericBatch NativeInternedParsePass NumericParsePass OrderedNameTable
open NativeFinishEditPatch

/-- `NativeFinishEditPatch.Spec`, additionally stating how the state before the row commit agrees with the input: the side
sampling keeps all protected cells, and the relay keeps all cells outside its registers, destination buffers and new width cells. -/
def Spec := ∀ (σ w N base pc : ℕ) (a : RowUpdate) (b : RelayData) (W : Workspace) (cache : Cache)
    (P : Program) (ω : ℕ→BitVec w) (c : Config w),
  let p:=W.planes
  let trace:=visit p NativePermanentSidePackets.emptyCache ω (b.oldIDs++b.newIDs) cache c.coinPos
  let side:=fun i=>(trace.cache i).getD false
  a.arena.R=cap σ → NativePermanentPatchSides.Ready σ N base a.U b.oldSrc .old b.oldIDs W cache c →
  NativePermanentPatchSidePair.ReadyAfterOld σ N base a.U b.newSrc b.oldIDs b.newIDs W cache ω c → (∀i∈(b.oldIDs++b.newIDs),i<N) →
  (∀i,i<N → Safe a b (p.querySide+i) ∧ Safe a b (p.queryFlag+i)) →
  8*((NativeRelayCommitPatch.program a.mode).degree+1)*Nat.clog 2 (σ+3) ≤ w →
  (∀u:Config w,u.coinPos=trace.coins → cached u.mem p.querySide p.queryFlag N trace.cache →
    (∀i,128 ≤ i → NativePermanentPatchSidePair.Protected W (b.oldIDs++b.newIDs) trace.log i → u.mem i=c.mem i) →
    RelayReady a b W side (TemporarySideJournal.observe u)) →
  At P pc (NativeFinishEditPatch.code pc a.mode) → c.pc=pc →
  ∃ (cost words : ℕ) (start beforeCommit commitOut : NatState) (done : Finset ℕ),
    cost ≤ NativeFinishEditPatch.budget a b ∧ words ≤ NativeRelayCommitPatch.charge a.layers ∧
    let d:=run P ω c cost
    d.pc=NativeFinishEditPatch.endAt pc a.mode ∧ d.coinPos=trace.coins ∧ cached d.mem p.querySide p.queryFlag N trace.cache ∧
    DirectoryParseRepair.Output a.mode a.arena a.pass a.layers a.table a.top words a.row a.result a.old done beforeCommit commitOut ∧
    (∃ mid : NatState,(∀i,128 ≤ i → NativePermanentPatchSidePair.Protected W (b.oldIDs++b.newIDs) trace.log i →
        mid.mem i=(TemporarySideJournal.observe c).mem i) ∧
      ∀j,j∉NativeRelayLoadedPatch.changed → (j < b.oldDst ∨ b.oldDst+3*b.oldRows.length ≤ j) →
        (j < b.newDst ∨ b.newDst+3*b.newRows.length ≤ j) → (∀id∈(pack b.table b.oldRows).1,j≠DualPatchFringes.widths a.U+id) →
        (∀id∈(pack (pack b.table b.oldRows).2 b.newRows).1,j≠DualPatchFringes.widths a.U+id) → beforeCommit.mem j=mid.mem j) ∧
    Matches start (view d) ∧ start.mem passCell=a.pass+1 ∧ start.mem (header+8)=a.top+words ∧ start.mem (header+4)=a.table ∧ start.mem (header+5)=a.layers ∧
    start.mem cutCell=b.rank ∧ start.mem removeCell=b.oldRows.length ∧ start.mem arrayCell=b.newSrc ∧ start.mem lengthCell=b.newRows.length ∧
    (∀i,i≠cutCell → i≠removeCell → i≠arrayCell → i≠lengthCell → start.mem i=commitOut.mem i) ∧
    (∀l r,l<a.layers → rowAt commitOut.mem a.table l r → rowAt start.mem a.table l r) ∧
    wordsAt start.mem b.oldDst (source (spelling b.L') side b.oldIDs) ∧ wordsAt start.mem b.newDst (source (spelling b.L'') side b.newIDs) ∧
    widthPlane (DualPatchFringes.widths a.U) start.mem b.L'' ∧ d.input=c.input ∧ d.output=c.output ∧
    (∀i < cost,¬IsCompleted P (run P ω c i)) ∧ ∀i ≤ cost,
      usedCells (run P ω c i) ≤ usedCells c+↑cost+↑(7*(b.oldIDs.length+b.newIDs.length))
end DynApproxIdx.Main.NativeFinishEditPatchFramed


