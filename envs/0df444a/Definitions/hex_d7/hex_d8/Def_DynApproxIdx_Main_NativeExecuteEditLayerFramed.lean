-- Prove2me | Definitions.hex_d7.hex_d8.Def_DynApproxIdx_Main_NativeExecuteEditLayerFramed
-- name    : DynApproxIdx_Main_NativeExecuteEditLayerFramed
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T11:25:54.19712+00:00
-- url     : https://prove2.me/theorems/d7d893b5-7148-5821-8d56-985d99b0648d
-- title:
--   One edit layer with the frame of the state before the row commit
-- statement:
--   One layer of the fixed-scale edit directory as in the accepted result, where additionally the state before the row commit is related to the layer's input: the bank selection keeps all but the window limits, and the state before the commit agrees with the emitted state on the protected cells of the side sampling and outside the relay writes.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_1e.hex_66.Def_DynApproxIdx_Main_NativeExecuteEditLayer
import Definitions.hex_ec.hex_cb.Def_DynApproxIdx_Main_NativeFinishEditPatchFramed

namespace DynApproxIdx.Main.NativeExecuteEditLayerFramed
open DynBrooks RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativeAllQuerySides FixedScaleController DirectoryParseRepair NativePatchWindowLoad
open NativePermanentSideArguments NativeMeasuredSplice NativeNumericFormation NativeReplacementTree MeasuredParseEndpoints NativeEditFringes
open NativePatchRelay NativeNumericBatch NativeInternedParsePass NumericParsePass OrderedNameTable NativeFinishEditPatch
open NativeExecutePatchPair NativeAdvanceEditPatchHeader
open NativeExecuteEditLayer

/-- How the state before the row commit of a layer relates to the layer's input: the bank
selection keeps all cells but the window limits, the emission keeps the cells of its frame, the
side sampling keeps its protected cells and the relay keeps all cells outside its writes. -/
def Frame {w : ℕ} (p : Plan) (W : Workspace) (cache : Cache) (ω : ℕ→BitVec w) (c u v : Config w)
    (so sn : ℕ) (L' L'' : List ParseSymbol) (beforeCommit : NatState) : Prop :=
  let b:=p.relay so sn L' L''
  let trace:=visit W.planes NativePermanentSidePackets.emptyCache ω (b.oldIDs++b.newIDs) cache c.coinPos
  BankFrame p c u ∧
  ∃ mid : NatState,(∀i,128 ≤ i → NativePermanentPatchSidePair.Protected W (b.oldIDs++b.newIDs) trace.log i →
      mid.mem i=(TemporarySideJournal.observe v).mem i) ∧
    ∀j,j∉NativeRelayLoadedPatch.changed → (j < b.oldDst ∨ b.oldDst+3*b.oldRows.length ≤ j) →
      (j < b.newDst ∨ b.newDst+3*b.newRows.length ≤ j) → (∀id∈(pack b.table b.oldRows).1,j≠DualPatchFringes.widths (p.update 0 0).U+id) →
      (∀id∈(pack (pack b.table b.oldRows).2 b.newRows).1,j≠DualPatchFringes.widths (p.update 0 0).U+id) → beforeCommit.mem j=mid.mem j

/-- `NativeExecuteEditLayer.Spec`, additionally relating the state before the row commit to the
layer's input through the bank state `u` and the emitted state `v`. -/
def Spec := ∀ (σ w N base pc : ℕ) (p : Plan) (W : Workspace) (cache : Cache)
    (P : Program) (ω : ℕ→BitVec w) (c : Config w),
  BankReady σ p c → (∀u:Config w,BankFrame p c u → ParentReady σ p u) →
  (∀ (so sn wo wn root : ℕ) (L' L'' : List ParseSymbol) (u v : Config w),
    let b:=p.relay so sn L' L''
    BankFrame p c u → Emitted p b wo wn root u v → FinishReady σ N base (p.update wo wn) b W cache ω v) →
  At P pc (code pc p.op) → c.pc=pc →
  ∃ (cost wo wn words root so sn : ℕ) (L' L'' : List ParseSymbol) (u v : Config w) (start beforeCommit commitOut : NatState) (done : Finset ℕ),
    Outcome N pc p W cache P ω c cost wo wn words root so sn L' L'' u v start beforeCommit commitOut done ∧
    Frame p W cache ω c u v so sn L' L'' beforeCommit
end DynApproxIdx.Main.NativeExecuteEditLayerFramed


