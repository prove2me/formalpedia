-- Prove2me | solution 2 for OneillCenterVortexKnCerts.thm1_kn_d4_m25_identities
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:51.622358+00:00
-- url     : https://prove2.me/submissions/f805ee8c-eba2-49a7-bdab-c719fb07253b

import Mathlib
theorem solution :
    Nat.beq (25 * 25 + 4 * 25 - 10) (143 * 5) = true ∧
    Nat.beq (25 * 25 + 4 * 25 + 6) 731 = true ∧
    Nat.beq (25 * 25 + 12 * 25 - 2) 923 = true ∧
    Nat.blt (11 * 5) (7 * 9) = true ∧
    Nat.blt (11 * 5) (7 * 8) = true ∧
    Nat.blt (25 * 5) (7 * 18) = true := by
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
