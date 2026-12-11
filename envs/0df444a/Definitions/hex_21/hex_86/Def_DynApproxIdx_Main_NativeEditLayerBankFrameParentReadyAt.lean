-- Prove2me | Definitions.hex_21.hex_86.Def_DynApproxIdx_Main_NativeEditLayerBankFrameParentReadyAt
-- name    : DynApproxIdx_Main_NativeEditLayerBankFrameParentReadyAt
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T20:12:48.688205+00:00
-- url     : https://prove2.me/theorems/2186af7a-0790-52b9-8b31-ca532329f6e1
-- title:
--   Parent readiness with dictionary provenance after bank selection
-- statement:
--   If a layer has its parse fringe input and high-water facts before bank selection, and buffer preparation establishes both the old-window readiness and the provenance-aware new-window readiness together with the old dictionary's source floor, then the fringe input transports through bank selection and yields the origin-aware ParentReadyAt callback required by the provenance-carrying edit runner.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_8f.hex_fb.Def_DynApproxIdx_Main_NativeEditLayerBankFrameFringeInput
import Definitions.hex_d1.hex_60.Def_DynApproxIdx_Main_NativeExecuteEditLayerOrigin

namespace DynApproxIdx.Main.NativeEditLayerBankFrameParentReadyAt
open DynBrooks TemporarySideJournal FixedScaleController DirectoryParseRepair DualPatchFringes
open NativeExecuteEditLayer NativeExecuteEditLayerOrigin NativePrepareEditPatchBuffers
open NativeExecutePatchPair NativeExecutePatchPairOrigin NativeEditFringes SignatureArena

/-- Transport the parse fringe precondition through bank selection and package the provenance-
aware old/new window callback and its old-dictionary floor as the origin runner's parent input. -/
def Spec : Prop :=
  ∀ {w : ℕ} (σ : ℕ) (p : Plan) (c u : Config w),
    160 ≤ p.current.table →
    DirectoryParseRepair.highReady
      (DirectoryParseRepair.minSource p.current.table p.current.layers) p.current.old →
    DualPatchFringes.Input p.op p.current.arena p.current.table p.current.pass p.current.layers
      p.current.top p.current.U p.current.row p.current.original p.current.old p.decode p.name p.current.cut
      p.oldMiddle p.newMiddle p.before p.after p.current.widths p.current.sides
      (TemporarySideJournal.observe c) →
    8*((NativePrepareEditPatchBuffers.program p.op).degree+1)*Nat.clog 2 (σ+3) ≤ w →
    NativeExecutePatchPair.WordWidth σ w p.edges →
    (∀ d : Config w,
      NativePrepareEditPatchBuffers.Result p.op p.current.U p.current.cut p.oldMiddle p.newMiddle
        p.current.original p.decode p.name p.before p.after p.current.widths p.current.sides
        (TemporarySideJournal.observe u) (TemporarySideJournal.observe d) →
      NativeExecutePatchPair.Ready σ p.radix p.current.top p.root .old p.edges p.left p.current.widths
        p.current.sides p.dictionary p.vocabulary d ∧
      NativeExecutePatchPairOrigin.ReadyAfterOld σ p.radix p.current.top p.root p.edges p.left p.right
        p.current.widths p.current.sides p.dictionary p.vocabulary d ∧
      ∀i∈SignatureProvenance.optional ((SignatureArena.observe d).put 50 p.root) 50 p.dictionary,160 ≤ i) →
    NativeExecuteEditLayer.BankFrame p c u →
    NativeExecuteEditLayerOrigin.ParentReadyAt σ p u

end DynApproxIdx.Main.NativeEditLayerBankFrameParentReadyAt


