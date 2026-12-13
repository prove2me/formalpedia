-- Prove2me | solution 2 for BesselWronskianParity.small_beta_rho_leading_coeffs
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:04.093829+00:00
-- url     : https://prove2.me/submissions/017439ec-44f6-4203-8155-be3d9efa34a6

import Mathlib
import Definitions.hex_8e.hex_85.Def_BesselWronskianParity_9X38F6

open BesselWronskianParity
theorem solution :
    (128 * 4 : Int) = 512
    ∧ (256 * 2 : Int) = 512
    ∧ (2 * 2048 : Int) = 8 * 512
    ∧ (2048 * 2 : Int) = 16 * 256 := by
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
