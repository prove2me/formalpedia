-- Prove2me | solution 2 for Airr_9Q3TDC.thm1_sub260_allN_breakthrough
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:15:05.292884+00:00
-- url     : https://prove2.me/submissions/a88941f8-2bad-4328-9fd3-baade898666d

import Mathlib
theorem solution :
    2591 < 2600 ∧ 2685 < 2700 ∧ 2790 < 2800 ∧
    2827 < 2871 ∧ 2790 < 2842 ∧ 2685 < 2765 ∧ 2591 < 2688 := by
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
