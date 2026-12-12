-- Prove2me | solution 1 for DynApproxIdx.Main.native_parse_patch_schedule
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T08:42:34.813511+00:00
-- url     : https://prove2.me/submissions/44f11dbe-9c66-4f74-9c51-d313cd698ff3

import Definitions.hex_38.hex_10.Def_DynApproxIdx_Main_NativeParsePatchSchedule
import Theorems.hex_be.hex_8f.Thm_DynApproxIdx_Main_native_parse_patch_lift

open DynApproxIdx.Main
open DynApproxIdx.Main.LocalParseSplice DynApproxIdx.Main.MeasuredSequence DynApproxIdx.Main.MeasuredParseEndpoints DynApproxIdx.Main.NativeParsePatchLift DynApproxIdx.Main.NativeParsePatchSchedule DynApproxIdx.Main.NativeGoodTextImage

theorem solution : DynApproxIdx.Main.NativeParsePatchSchedule.Spec := by
  intro H ops trees before after initial hinitial htrees j hj
  induction j with
  | zero =>
      simpa [patchAt, levelText] using hinitial
  | succ j ih =>
      have hjH : j < H := by omega
      have prev := ih (by omega)
      have oldLevel := htrees j hjH
      have lifted := native_parse_patch_lift (ops j) (trees j) (patchAt ops trees initial j)
        (levelText ops before j) (levelText ops after j) oldLevel.1 oldLevel.2 prev.1
      refine ⟨?_, ?_, ?_⟩
      · simpa [patchAt, levelText] using lifted.2.2.2
      · have hb := lifted.2.1
        have hp := prev.2.1
        simp [patchAt]
        omega
      · have hb := lifted.2.2.1
        have hp := prev.2.2
        simp [patchAt]
        omega

