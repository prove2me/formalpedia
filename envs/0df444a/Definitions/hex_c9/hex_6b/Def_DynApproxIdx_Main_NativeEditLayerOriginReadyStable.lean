-- Prove2me | Definitions.hex_c9.hex_6b.Def_DynApproxIdx_Main_NativeEditLayerOriginReadyStable
-- name    : DynApproxIdx_Main_NativeEditLayerOriginReadyStable
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T21:14:05.821653+00:00
-- url     : https://prove2.me/theorems/c96bcf33-2731-5541-a67e-5d1ae0ca425c
-- title:
--   Stable directory scans retain origin-aware edit-layer readiness
-- statement:
--   A ready parse layer with dual-fringe data and prepared-window callbacks remains ready after a directory scan that preserves persistent memory and random-tape position. The result is the full origin-aware schedule precondition, including bank selection, provenance-aware parent readiness, and finish-side readiness.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_30.hex_77.Def_DynApproxIdx_Main_NativeDualPatchFringeStable
import Definitions.hex_e1.hex_e4.Def_DynApproxIdx_Main_NativeEditDirectoryStepOrigin
import Definitions.hex_21.hex_86.Def_DynApproxIdx_Main_NativeEditLayerBankFrameParentReadyAt

namespace DynApproxIdx.Main.NativeEditLayerOriginReadyStable
open DynBrooks TemporarySideJournal FixedScaleController DirectoryParseRepair DualPatchFringes
open NativeExecuteEditLayer NativeExecuteEditLayerOrigin NativeEditDirectoryStepOrigin
open NativeEditLayerBankFrameParentReadyAt NativePrepareEditPatchBuffers NativeExecutePatchPair
open NativeEditDirectoryStep NativePermanentSideArguments NativeLazyParseSide
open NativeExecutePatchPairOrigin NativeNumericFormation

/-- Assemble the origin-aware per-layer schedule precondition from one ready parse image and
conditions that survive the directory runner's stable scan. -/
def Spec : Prop :=
  ∀ {w : ℕ} (σ N base : ℕ) (p : Plan) (W : Workspace) (cache : Cache)
    (ω : ℕ → BitVec w) (c : Config w),
    Guard σ p.current.table p.current.pass p.current.layers p.current.row c →
    p.current.pass < p.current.layers →
    p.current.row.half = halfMode p.op →
    BankReady σ p c →
    DualPatchFringes.Input p.op p.current.arena p.current.table p.current.pass p.current.layers
      p.current.top p.current.U p.current.row p.current.original p.current.old p.decode p.name
      p.current.cut p.oldMiddle p.newMiddle p.before p.after p.current.widths p.current.sides
      (TemporarySideJournal.observe c) →
    DirectoryParseRepair.highReady
      (DirectoryParseRepair.minSource p.current.table p.current.layers) p.current.old →
    8*((NativePrepareEditPatchBuffers.program p.op).degree+1)*Nat.clog 2 (σ+3) ≤ w →
    WordWidth σ w p.edges →
    (∀ (d : Config w), (∀ i,128 ≤ i → d.mem i=c.mem i) → d.coinPos=c.coinPos →
      ∀ (u : Config w), BankFrame p d u →
      ∀ (z : Config w),
        NativePrepareEditPatchBuffers.Result p.op p.current.U p.current.cut p.oldMiddle p.newMiddle
          p.current.original p.decode p.name p.before p.after p.current.widths p.current.sides
          (TemporarySideJournal.observe u) (TemporarySideJournal.observe z) →
        Ready σ p.radix p.current.top p.root .old p.edges p.left p.current.widths
          p.current.sides p.dictionary p.vocabulary z ∧
        NativeExecutePatchPairOrigin.ReadyAfterOld σ p.radix p.current.top p.root p.edges
          p.left p.right p.current.widths p.current.sides p.dictionary p.vocabulary z ∧
        ∀i∈SignatureProvenance.optional
          ((SignatureArena.observe z).put 50 p.root) 50 p.dictionary,160 ≤ i) →
    (∀ (d : Config w), (∀ i,128 ≤ i → d.mem i=c.mem i) → d.coinPos=c.coinPos →
      ∀ (u : Config w) (so sn wo wn root : ℕ) (L' L'' : List ParseSymbol)
        (u' v : Config w),
        let b := p.relay so sn L' L''
        BankFrame p d u → Emitted p b wo wn root u u' →
        PublishedDictionary σ p wo wn root u u' →
        FinishReady σ N base (p.update wo wn) b W cache ω u') →
    NativeEditDirectoryStepOrigin.Ready σ N base p W cache ω c

end DynApproxIdx.Main.NativeEditLayerOriginReadyStable


