-- Prove2me | solution 2 for QuantumChemotaxis.T06_threshold_one_fifth_to_one_third
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:36.100779+00:00
-- url     : https://prove2.me/submissions/0326d891-40b0-40ae-b04b-d5c0acfc14f4

import Mathlib
theorem solution (A : Int) (hA : 1 ≤ A) :
    3 * A + 2 ≤ 5 * A ∧ 3 * A < 3 * A + 2 := by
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
