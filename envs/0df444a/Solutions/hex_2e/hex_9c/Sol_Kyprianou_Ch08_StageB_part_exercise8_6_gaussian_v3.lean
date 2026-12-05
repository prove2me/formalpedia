-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.part_exercise8_6_gaussian_v3
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:33:45.822874+00:00
-- url     : https://prove2.me/submissions/6fef4121-d882-42c0-bb82-f0ca8d949b5e

import Definitions.hex_74.hex_95.Def_Kyprianou_Ch08_Exercise86_v3
import Theorems.hex_45.hex_2a.Thm_Kyprianou_Ch08_StageB_part_exercise8_6_gaussian_strict_v3
import Theorems.hex_5d.hex_bb.Thm_Kyprianou_Ch08_StageB_source_gaussian_creeping_origin_formula

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch08 Kyprianou.Ch08.StageB

theorem solution : exercise8_6_gaussian_v3 := by
  intro Ω mΩ P hP D ψ W hψ hW x hx hσ
  rcases lt_or_eq_of_le hx with hlt | rfl
  · exact part_exercise8_6_gaussian_strict_v3 P D ψ W hψ hW x hlt hσ
  · simpa only [neg_zero] using
      source_gaussian_creeping_origin_formula P D ψ W hψ hW hσ
