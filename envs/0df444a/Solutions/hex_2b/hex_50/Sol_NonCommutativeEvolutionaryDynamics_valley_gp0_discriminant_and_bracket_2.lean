-- Prove2me | solution 2 for NonCommutativeEvolutionaryDynamics.valley_gp0_discriminant_and_bracket
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:50.160635+00:00
-- url     : https://prove2.me/submissions/b827e91a-0ab2-4371-901b-1e16c7a05f6e

import Mathlib
import Definitions.hex_d8.hex_b1.Def_NonCommutativeEvolutionaryDynamics_9MQ8ES

open NonCommutativeEvolutionaryDynamics
theorem solution :
    let b : Int := -3
    let c : Int := 4
    let d : Int := -3
    let disc : Int := b*b*c*c - 4*c*c*c - 4*b*b*b*d - 27*d*d + 18*b*c*d
    disc = -31 ∧
    chiKv_1021 168 100 < 0 ∧
    0 < chiKv_1021 169 100 ∧
    3 * 169 - 300 < 2 * 104 := by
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
