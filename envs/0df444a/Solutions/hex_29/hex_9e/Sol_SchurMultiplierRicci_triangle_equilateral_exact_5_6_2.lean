-- Prove2me | solution 2 for SchurMultiplierRicci.triangle_equilateral_exact_5_6
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:38.156932+00:00
-- url     : https://prove2.me/submissions/487956e5-d7b3-4e7c-b6b7-396ae4fd3caf

import Mathlib
theorem solution :
    (2 * 2 + 1 * 1 : Int) * 6 = 5 * (2 * (2 + 1)) ∧
    5 * 2 < 3 * 6 := by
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
