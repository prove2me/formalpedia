-- Prove2me | solution 4 for QuantumImmunology.T35_mimicry_pythagorean_witness_5_13
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:15:04.20278+00:00
-- url     : https://prove2.me/submissions/4d0ff841-60fd-4c60-a2c9-704c97a69c42

import Mathlib
theorem solution :
    ((-124 : Int) * 1 + 30 * 5 = 26 * 1) ∧
    (30 * 1 + 20 * 5 = 26 * 5) ∧
    (1 * 1 + 5 * 5 = 26) := by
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
