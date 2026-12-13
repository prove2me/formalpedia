-- Prove2me | solution 2 for QuantumChemotaxis.T21_quantum_shatters_asymmetric_reset_r1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:30.317854+00:00
-- url     : https://prove2.me/submissions/f40ad01a-c474-42ed-9cc8-089e73478b87

import Mathlib
theorem solution :
    345 * 27 > 16 * 512 ∧ 345 * 27 = 9315 ∧ 16 * 512 = 8192 := by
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
