-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.part_exercise8_5_i_v2_clean
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-11T15:20:56.37347+00:00
-- url     : https://prove2.me/submissions/675cefa2-ed1f-4cf9-8169-ed380159ff93

--
-- CLEAN RE-PUBLICATION (campaign round 59, route B6).
-- Original card   : Kyprianou.Ch08.StageB.part_exercise8_5_i_v2
-- Original proof   : submission 95d410a2-7845-40dc-89a0-340625a5e89e by WillR (2026-11-24T16:31:39.805594+00:00)
-- Same statement, same mathematics.  The only change: the historical
-- decomposition rows that carried the false-as-typed children are not
-- reproduced, and every replaced child is referred to by its clean name.
-- Attribution: the proof above is the work of WillR.
--

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_e5.hex_e0.Thm_Kyprianou_Ch08_StageB_p2m85_positive_discount_z_ratio
import Theorems.hex_7e.hex_f3.Thm_Kyprianou_Ch08_StageB_p2m85_zero_discount_coefficient_match_clean
import Theorems.hex_7d.hex_95.Thm_Kyprianou_Ch08_StageB_p2m85_positive_discount_shift_ratio
import Theorems.hex_5f.hex_25.Thm_Kyprianou_Ch08_StageB_p2m85_zero_discount_shift_ratio_clean
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem solution : exercise8_5_i := by
  intro Ω mΩ P hP D ψ W hψ hW
  refine ⟨fun q hq => p2m85_positive_discount_z_ratio D ψ W hψ hW q hq,
    p2m85_zero_discount_coefficient_match_clean D ψ W hψ hW, ?_⟩
  intro q x hq
  rcases hq.eq_or_lt with h | h
  · subst q
    exact p2m85_zero_discount_shift_ratio_clean D ψ W hψ hW x
  · exact p2m85_positive_discount_shift_ratio D ψ W hψ hW q x h
