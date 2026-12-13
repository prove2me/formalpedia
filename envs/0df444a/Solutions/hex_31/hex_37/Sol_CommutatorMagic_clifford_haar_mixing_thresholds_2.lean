-- Prove2me | solution 2 for CommutatorMagic.clifford_haar_mixing_thresholds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:03.827761+00:00
-- url     : https://prove2.me/submissions/b49a7ed9-313c-457b-94a7-e4fbe4e321c8

import Mathlib
import Definitions.hex_cc.hex_06.Def_CommutatorMagic_9R4V2A

open CommutatorMagic
theorem solution (p q : Int) :
    (135 * (2 * q - p) ≤ 144 * q ↔ 15 * p ≥ 14 * q) ∧
    (81 * (5 * q - 3 * p) ≤ 180 * q ↔ 27 * p ≥ 25 * q) := by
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
