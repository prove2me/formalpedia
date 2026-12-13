-- Prove2me | solution 1 for DynApproxIdx.Main.native_scheduled_concrete_rows
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T02:51:15.564659+00:00
-- url     : https://prove2.me/submissions/155a993b-a54e-4507-88fa-f97893fb2b19

import Definitions.hex_10.hex_64.Def_DynApproxIdx_Main_NativeScheduledConcreteRows
import Theorems.hex_95.hex_0c.Thm_DynApproxIdx_Main_native_concrete_aligned_plan_rows

open DynApproxIdx.Main
open NativeScheduledConcreteRows NativeConcreteAlignedPlanRows
open NativeConcretePlanPatchRows NativeExecuteEditLayer NativeFinishEditPatch
open NativeEditLayerMeaning NativeParsePatchSchedule NativeReplacementTree NativeFaithfulExtend

theorem solution : NativeScheduledConcreteRows.Spec := by
  intro bits ops trees initial j p so sn wo wn root Lmid Lnew s d hop htree haligned hemitted
  have hrows := native_concrete_aligned_plan_rows p (NativeParsePatchSchedule.patchAt ops trees initial j)
    so sn wo wn root Lmid Lnew s d haligned hemitted
  simpa [NativeParsePatchSchedule.patchAt, hop, htree] using hrows

