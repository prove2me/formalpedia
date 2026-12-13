-- Prove2me | solution 2 for OneillCenterVortexKnCerts.thm4_k4_full_vs_rooted_and_d4_m25_order
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:51.011605+00:00
-- url     : https://prove2.me/submissions/e6b01381-6747-482c-80fa-b475093dd93f

import Mathlib
theorem solution :
    Nat.blt 11 19 = true ∧
    Nat.blt 19 31 = true ∧
    Nat.blt (143 * 5) 731 = true ∧
    Nat.blt 731 923 = true ∧
    Nat.beq (3 * 23) 69 = true ∧
    Nat.beq (3 * 253) 759 = true ∧
    Nat.beq (69 + 759) 828 = true ∧
    Nat.beq (3 * 276) 828 = true := by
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
