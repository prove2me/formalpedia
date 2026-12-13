-- Prove2me | solution 2 for UnitaryCayleySNFCore.t07_3q_collapse_counts
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:15:13.893657+00:00
-- url     : https://prove2.me/submissions/1b312162-b952-4b5c-a5f5-03a491016475

import Mathlib
theorem solution :
    7 + 1 + 2 + 1 + 4 = 15 ∧
    9 + 3 + 3 + 6 = 21 ∧
    13 + 7 + 1 + 2 + 10 = 33 ∧
    15 + 9 + 1 + 1 + 1 + 12 = 39 := by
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
