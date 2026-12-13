-- Prove2me | solution 2 for NonCommutativeEvolutionaryDynamics.l3_odd_threshold_cubic_bracket
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:01.234637+00:00
-- url     : https://prove2.me/submissions/cfbc8c60-16e5-427b-9017-7b1540075907

import Mathlib
import Definitions.hex_d8.hex_b1.Def_NonCommutativeEvolutionaryDynamics_9MQ8ES

open NonCommutativeEvolutionaryDynamics
theorem solution :
    let C3_scaled (a b : Int) : Int := a^3 + 11 * a^2 * b + 43 * a * b^2 - 63 * b^3
    let a : Int := 10559
    let b : Int := 10000
    C3_scaled 111 100 < 0 ∧
    0 < C3_scaled 112 100 ∧
    10000 * (a * b * (a^2 + 7 * b^2)) > 4005 * ((a^2 + b^2) * (a^2 + 9 * b^2)) := by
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
