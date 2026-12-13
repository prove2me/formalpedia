-- Prove2me | solution 2 for TwoPathSNFCycleSquare.thm5_exact_inverse_and_circulant_certificates
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:25.641965+00:00
-- url     : https://prove2.me/submissions/2c6e1a1a-9c0a-4766-8b79-cf0e727b63a4

import Mathlib
import Definitions.hex_99.hex_b3.Def_TwoPathSNFCycleSquareCore_8CY991

open TwoPathSNFCycleSquare
theorem solution :
    checkInv 4 = true ∧ checkInv 5 = true ∧ checkInv 6 = true ∧
    checkInv 7 = true ∧ checkInv 8 = true ∧
    eqInt (delta2C 8 4) (-2) = true ∧ eqInt (delta2C 9 4) (-1) = true ∧
    eqInt (delta2C 10 5) (-2) = true ∧ eqInt (delta2C 11 5) (-2) = true := by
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
