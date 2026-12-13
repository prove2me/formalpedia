-- Prove2me | solution 2 for QuantumMolecularMotors.T30_reentrant_witness_A1_super_poissonian
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:29.488771+00:00
-- url     : https://prove2.me/submissions/3c0739bb-7890-4dad-bf1b-ba06c977d5d6

import Mathlib
theorem solution :
    (1 * 16 * 3 - 49) = -1 ∧ 4 * (16 + 49) = 260 ∧ -1 < 0 := by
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
