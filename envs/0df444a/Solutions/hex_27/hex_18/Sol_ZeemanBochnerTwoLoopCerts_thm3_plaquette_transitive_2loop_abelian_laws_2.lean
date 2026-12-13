-- Prove2me | solution 2 for ZeemanBochnerTwoLoopCerts.thm3_plaquette_transitive_2loop_abelian_laws
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:45.197686+00:00
-- url     : https://prove2.me/submissions/d92cd343-36d8-4bea-900f-ee3286b92237

import Mathlib
theorem solution :
    Nat.beq (11 * 11) 121 = true ∧
    Nat.beq (8 * 8) 64 = true ∧
    Nat.beq (32 * 64) 2048 = true ∧
    Nat.beq (128 * 64) 8192 = true ∧
    Nat.beq (11 * 8) (24 * 3 + 16) = true ∧
    Nat.blt 64 121 = true := by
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
