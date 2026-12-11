-- Prove2me | Definitions.hex_13.hex_e4.Def_DynApproxIdx_Main_NativeEditLayerBankFrameParentReady
-- name    : DynApproxIdx_Main_NativeEditLayerBankFrameParentReady
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T19:27:29.951365+00:00
-- url     : https://prove2.me/theorems/13e460ea-5e27-59b0-be2a-1b49742844d8
-- title:
--   Bank selection transports full input into edit-executor readiness
-- statement:
--   For a parse level whose placed dictionary records lie beyond the permanent source floor, a valid dual-fringe input survives patch-bank selection. If the temporary parent-buffer origin fits, the selector and patch-window programs fit the word width, and the post-buffer callback establishes both patch-window readiness conditions, then the edit executor receives its full ParentReady contract.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217. Fixed-scale approximate indexing; patch-window preparation and memory framing.

import Definitions.hex_8f.hex_fb.Def_DynApproxIdx_Main_NativeEditLayerBankFrameFringeInput

namespace DynApproxIdx.Main.NativeEditLayerBankFrameParentReady
open DynBrooks TemporarySideJournal FixedScaleController DirectoryParseRepair DualPatchFringes
open NativeExecuteEditLayer NativePrepareEditPatchBuffers NativeExecutePatchPair

/-- Transport the persistent fringe image through bank selection and package the remaining
buffer-preparation obligations as the executor's parent-readiness callback. -/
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
      NativeExecutePatchPair.ReadyAfterOld σ p.radix p.current.top p.edges p.left p.right
        p.current.widths p.current.sides p.dictionary p.vocabulary d) →
    BankFrame p c u →
    ParentReady σ p u
end DynApproxIdx.Main.NativeEditLayerBankFrameParentReady


