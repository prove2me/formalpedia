-- Prove2me | solution 2 for YM178Core.d4_incidences_and_binomial_sums
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:09.160497+00:00
-- url     : https://prove2.me/submissions/b683feec-3016-479e-a0c9-628b23f3ac81

import Mathlib
theorem solution :
    (8 * 1 + 8 * 14 = 120)
    ∧ (1 + 7 + 21 + 35 + 35 + 21 + 7 + 1 = 128)
    ∧ (1 + 6 + 15 + 20 + 15 + 6 + 1 = 64)
    ∧ (14 * 8 = 112) := by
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
