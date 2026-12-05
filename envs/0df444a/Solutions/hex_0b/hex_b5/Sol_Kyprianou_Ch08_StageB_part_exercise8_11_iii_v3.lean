-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.part_exercise8_11_iii_v3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:07:34.239419+00:00
-- url     : https://prove2.me/submissions/2c31687b-9404-4769-9ab1-5eb728de8a73
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_3e.hex_2e.Def_Kyprianou_Ch08_Exercise811MinimalStorage_v3
import Theorems.hex_8f.hex_0a.Thm_Kyprianou_Ch08_StageB_storage_minimal_exists_unique_v1
import Theorems.hex_59.hex_39.Thm_Kyprianou_Ch08_StageB_storage_pre_emptying_clipping_v1
import Theorems.hex_9b.hex_56.Thm_Kyprianou_Ch08_StageB_storage_infimum_reflected_weak_strict_v1
import Theorems.hex_6e.hex_df.Thm_Kyprianou_Ch08_StageB_part_result8_10_ii_v2

open MeasureTheory Filter Set ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution : StorageV2.exercise8_11_iii_postContactCorrected := by
  intro Ω _ P _ D ψ W hψ hW q x c hq hx hxc
  obtain ⟨hz, hLap⟩ := part_result8_10_ii_v2 Ω P D ψ W hψ hW q (c-x) c
    hq.le (hx.trans hxc) (sub_nonneg.mpr hxc.le) (sub_le_self _ hx.le)
  refine ⟨storage_minimal_exists_unique_v1 Ω P D x c hx hxc, hz, ?_⟩
  intro S
  have hc := storage_pre_emptying_clipping_v1 Ω P D x c hx hxc S
  have hs := storage_infimum_reflected_weak_strict_v1 Ω P D x c hx hxc
  rw [← hLap]
  apply integral_congr_ae
  filter_upwards [hc, hs] with w hcw hsw
  exact congrArg (discountedAt q) (hcw.1.trans hsw)
