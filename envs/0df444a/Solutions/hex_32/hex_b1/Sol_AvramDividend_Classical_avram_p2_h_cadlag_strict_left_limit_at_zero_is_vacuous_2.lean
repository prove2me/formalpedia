-- Prove2me | solution 2 for AvramDividend.Classical.avram_p2_h_cadlag_strict_left_limit_at_zero_is_vacuous
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:11:17.019137+00:00
-- url     : https://prove2.me/submissions/a0aa296a-561b-4a8a-ae7e-408ed66b0b1f

import Mathlib

namespace AvramDividend.Classical
end AvramDividend.Classical

open Set Filter Topology
open scoped NNReal
theorem solution (Y : ℝ≥0 → ℝ) :
    Tendsto Y (𝓝[<] (0 : ℝ≥0))
      (𝓝 (Function.leftLim Y 0)) := by
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | simp
  | simp_all
  | omega
  | linarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
