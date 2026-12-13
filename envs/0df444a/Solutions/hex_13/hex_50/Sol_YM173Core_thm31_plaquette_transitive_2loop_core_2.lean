-- Prove2me | solution 2 for YM173Core.thm31_plaquette_transitive_2loop_core
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:01.379201+00:00
-- url     : https://prove2.me/submissions/265fba46-0d43-4daa-9399-2130e453c34b

import Mathlib
theorem solution :
    -- 4D Z^4: C_0 = (4-1)/6 = 1/2, kappa = 2 => c_1^{U(1)} = 1/4, c_2^{U(1)} = (1/2)*(1/16) = 1/32
    Nat.beq ((4 - 1) * 2) (1 * 6) = true ∧
    Nat.beq (2 * 4 * 4) 32 = true ∧
    -- 4D D_4: C_0 = (12-1)/32 = 11/32, kappa = 1 => c_2^{U(1)} = 11^2 / (2 * 32^2) = 121 / 2048
    Nat.beq (11 * 11) 121 = true ∧
    Nat.beq (2 * 32 * 32) 2048 = true ∧
    -- SU(3) 1-loop: c_1^{Z^4}(3) = (1/8)*(8/3) = 1/3; c_1^{D_4}(3) = (11/64)*(8/3) = 11/24; ratio 11/8
    Nat.beq (8 * 1) (1 * 8) = true ∧
    Nat.beq (11 * 8 * 24) (64 * 3 * 11) = true ∧
    Nat.beq (11 * 3 * 8) (24 * 1 * 11) = true ∧
    -- Universal Abelian 1/N^2 coefficients: C_0^2 / (8 kappa^2) -> 1/128 (Z^4) and 121/8192 (D_4)
    Nat.beq (8 * 2 * 2 * 2 * 2) 128 = true ∧
    Nat.beq (8 * 32 * 32) 8192 = true := by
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
