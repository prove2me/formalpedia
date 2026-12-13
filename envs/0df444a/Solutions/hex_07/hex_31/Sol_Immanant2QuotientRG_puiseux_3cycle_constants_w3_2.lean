-- Prove2me | solution 2 for Immanant2QuotientRG.puiseux_3cycle_constants_w3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:13.240233+00:00
-- url     : https://prove2.me/submissions/7a08a0b5-51c8-4924-b6b7-afa54af6eac3

import Mathlib
import Definitions.hex_b4.hex_59.Def_Immanant2QuotientRG_92ZVHX

open Immanant2QuotientRG
theorem solution :
    (8 * (1 : Int) + (-3) = 5) ∧
    (4 * (-1 : Int) + 0 = -4) ∧
    (4 * (-1 : Int) + 0 ≠ 0) ∧
    (8 * (1 : Int) + 3 = 11) := by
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
