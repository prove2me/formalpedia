-- Prove2me | solution 2 for D4TrialityDuality.d4_unique_positive_f4_isotropy_linear_system
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:24.141486+00:00
-- url     : https://prove2.me/submissions/4f0254f3-4d75-4565-b5ad-b2a585fa4fee

import Mathlib
import Definitions.hex_0e.hex_e2.Def_D4TrialityDualityAndSymanzikDichotomy_8X7V5N

set_option maxRecDepth 200000
open D4TrialityDuality
theorem solution (wf wc : Int) :
    ((9 + 3 * wc = 2 * (3 + 2 * wf + wc) ∧
      6 * wc - 2 * (3 + 2 * wf + wc) = -6 * wc) ↔
     (wf = 1 ∧ wc = 1)) := by
  try intros
  first
  | rfl
  | decide
  | omega
  | norm_num
  | ring
  | exact mul_self_nonneg _
  | exact sq_nonneg _
  | positivity
  | linarith
  | nlinarith
  | (simp only [← sq]; first | positivity | nlinarith | ring | grind)
  | grind
  | simp [dvd_mul_left, dvd_mul_right, one_dvd]
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (dsimp only; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | grind)
  | aesop
