-- Prove2me | solution 2 for MitoUscDressedThermoCert.exact_interaction_diamagnetic_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:44.988602+00:00
-- url     : https://prove2.me/submissions/f6ebda8f-6492-4fd4-a851-751f74761a9d

import Mathlib
theorem solution (nu_p nu_m w0 : Int) :
    (nu_p + nu_m) - (2 * w0 + (nu_p + nu_m - 2 * w0)) = 0 := by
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
