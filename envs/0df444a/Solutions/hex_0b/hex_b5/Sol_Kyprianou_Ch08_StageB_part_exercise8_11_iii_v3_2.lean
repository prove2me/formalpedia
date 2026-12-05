-- Prove2me | solution 2 for Kyprianou.Ch08.StageB.part_exercise8_11_iii_v3
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:56:55.001793+00:00
-- url     : https://prove2.me/submissions/24936f3e-79ac-4fa7-87b8-5a531a9d53d6

import Definitions.hex_3e.hex_2e.Def_Kyprianou_Ch08_Exercise811MinimalStorage_v3
import Theorems.hex_8f.hex_0a.Thm_Kyprianou_Ch08_StageB_storage_minimal_exists_unique_v1
import Theorems.hex_59.hex_39.Thm_Kyprianou_Ch08_StageB_storage_pre_emptying_clipping_v1
import Theorems.hex_f9.hex_a7.Thm_Kyprianou_Ch08_StageB_reflectedWeakStrictFromScaleTransformV1
import Theorems.hex_f3.hex_dc.Thm_Kyprianou_Ch08_StageB_aemeasurableReflectedInfStrictClockV1
import Theorems.hex_be.hex_ad.Thm_Kyprianou_Ch08_StageB_interiorReflectionNonpositiveBarrierClockZeroV1
import Theorems.hex_6e.hex_df.Thm_Kyprianou_Ch08_StageB_part_result8_10_ii_v2

open MeasureTheory Filter Set ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution : StorageV2.exercise8_11_iii_postContactCorrected := by
  intro Ω _ P _ D ψ W hψ hW q x c hq hx hxc
  have hi : 0 < c - x := sub_pos.mpr hxc
  have hc : 0 < c := hx.trans hxc
  have hi' : c - x ≤ c := sub_le_self _ hx.le
  obtain ⟨hz, hLap⟩ := part_result8_10_ii_v2 Ω P D ψ W hψ hW q (c-x) c
    hq.le hc hi.le hi'
  have hXm (t : ℝ≥0) : AEMeasurable (D.X t) P := by
    have h := (D.levy.stationary_increments 0 t).aemeasurable_fst
    have hz0 (w : Ω) : D.X 0 w = 0 := congrFun D.levy.start_zero w
    rw [zero_add] at h
    change AEMeasurable (fun w => D.X t w - D.X 0 w) P at h
    simpa only [hz0, sub_zero] using h
  have hMeas (b : ℝ) : AEMeasurable (reflectedInfExit D.X (c-x) b) P := by
    rcases lt_or_ge 0 b with hb | hb
    · exact aemeasurableReflectedInfStrictClockV1 P D.X D.levy.cadlag_ae hXm (c-x) b hb
    · exact aemeasurable_const.congr
        (interiorReflectionNonpositiveBarrierClockZeroV1 P D.X D.levy.cadlag_ae
          (congrFun D.levy.start_zero) (c-x) b hi hb).symm
  have hT := reflectedWeakStrictFromScaleTransformV1 Ω P D ψ (W 1) (hW 1 zero_le_one)
    x c hx hxc hMeas (fun b hb =>
      part_result8_10_ii_v2 Ω P D ψ W hψ hW 1 (c-x) b zero_le_one (hi.trans_le hb) hi.le hb)
  refine ⟨storage_minimal_exists_unique_v1 Ω P D x c hx hxc, hz, ?_⟩
  intro S
  have hs := storage_pre_emptying_clipping_v1 Ω P D x c hx hxc S
  rw [← hLap]
  apply integral_congr_ae
  filter_upwards [hs, hT] with w hsw hw
  exact congrArg (discountedAt q) (hsw.1.trans hw)
