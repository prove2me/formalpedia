-- Prove2me | solution 2 for QuantumSynapticPlasticity.T12_ep3_exact_infidelity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:44.983996+00:00
-- url     : https://prove2.me/submissions/8e962d60-a80e-44be-8d36-5163843d675a

import Mathlib
theorem solution (t2 : Int) :
    (12 + 8 * t2 + t2 * t2) - (4 + 4 * t2 + t2 * t2) = 4 * (2 + t2) := by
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
