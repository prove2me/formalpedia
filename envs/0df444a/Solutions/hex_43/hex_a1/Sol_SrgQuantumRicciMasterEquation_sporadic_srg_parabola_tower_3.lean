-- Prove2me | solution 3 for SrgQuantumRicciMasterEquation.sporadic_srg_parabola_tower
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:46.74927+00:00
-- url     : https://prove2.me/submissions/d5841701-3221-457b-999e-bf79d67c3578

import Mathlib
theorem solution :
    let sat (v k lam mu : Int) := (2 * k * mu - 4 * k + 4 * mu - lam * lam) * v > 4 * mu
    sat 27 16 10 8 ∧
    sat 112 30 2 10 ∧
    sat 275 112 30 56 ∧
    sat 1782 416 100 96 ∧
    sat 2300 891 378 324 ∧
    sat 3510 693 180 126 := by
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
