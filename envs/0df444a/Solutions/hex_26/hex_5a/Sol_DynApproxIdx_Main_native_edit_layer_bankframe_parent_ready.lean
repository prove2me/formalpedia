-- Prove2me | solution 1 for DynApproxIdx.Main.native_edit_layer_bankframe_parent_ready
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T19:34:38.061116+00:00
-- url     : https://prove2.me/submissions/8d8dd4f7-6f4e-426c-92a7-e39e0780ef47

import Definitions.hex_13.hex_e4.Def_DynApproxIdx_Main_NativeEditLayerBankFrameParentReady
import Theorems.hex_85.hex_d4.Thm_DynApproxIdx_Main_native_edit_layer_bankframe_fringe_input
import Theorems.hex_ad.hex_94.Thm_DynApproxIdx_Main_native_edit_layer_origin_fit

namespace DynApproxIdx.Main
open DynBrooks TemporarySideJournal FixedScaleController DirectoryParseRepair DualPatchFringes
open NativeExecuteEditLayer NativePrepareEditPatchBuffers NativeExecutePatchPair NativeEditFringes
open NativeEditLayerBankFrameParentReady

theorem solution_impl : NativeEditLayerBankFrameParentReady.Spec := by
  intro w σ p c u htable hhigh hin hdegree hwidth hprepared hframe
  have hinput := native_edit_layer_bankframe_fringe_input p c u htable hhigh hin hframe
  have horigin : NativePrepareEditPatchBuffers.origin p.op p.current.original p.decode p.current.cut <
      p.current.arena.R := by
    simpa [NativePrepareEditPatchBuffers.origin] using
      native_edit_layer_origin_fit p.op (sequence p.decode (DualPatchFringes.form p.current.original))
        p.current.cut p.current.arena.R hin.levelFit
  exact ⟨hinput, horigin, hdegree, hwidth, hprepared⟩
end DynApproxIdx.Main

theorem solution : DynApproxIdx.Main.NativeEditLayerBankFrameParentReady.Spec := DynApproxIdx.Main.solution_impl
