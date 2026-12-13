-- Prove2me | solution 2 for CommutatorMagic.d4_two_projection_crystal_to_finite_beta_splitting
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:53.12679+00:00
-- url     : https://prove2.me/submissions/451055d5-2863-49aa-9c90-0b4fccebe982

import Mathlib
import Definitions.hex_cc.hex_06.Def_CommutatorMagic_9R4V2A

open CommutatorMagic
theorem solution :
    (12 : Int) * 12 - 4 * 36 * 1 = 0 ∧
    (16 : Int) * 16 - 4 * 60 * 1 = 16 ∧
    (20 : Int) * 20 - 4 * 90 * 1 = 40 ∧
    (56 : Int) * 56 - 4 * 189 * 4 = 112 := by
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
