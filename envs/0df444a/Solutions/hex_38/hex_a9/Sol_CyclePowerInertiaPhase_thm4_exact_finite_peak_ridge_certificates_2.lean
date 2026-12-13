-- Prove2me | solution 2 for CyclePowerInertiaPhase.thm4_exact_finite_peak_ridge_certificates
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:25.639828+00:00
-- url     : https://prove2.me/submissions/42eeb7b9-a76f-4b91-bab7-d8654ae7cac4

import Mathlib
import Definitions.hex_a3.hex_28.Def_CyclePowerInertiaPhaseCore_8VF9AH

open CyclePowerInertiaPhase
theorem solution :
    checkPeakRidgeTriple 2 3 = true ∧
    checkPeakRidgeTriple 3 1 = true ∧
    checkPeakRidgeTriple 3 2 = true ∧
    checkPeakRidgeTriple 4 2 = true ∧
    checkPeakRidgeTriple 5 3 = true ∧
    checkPeakRidgeTriple 5 5 = true ∧
    checkPeakRidgeTriple 6 4 = true := by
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
