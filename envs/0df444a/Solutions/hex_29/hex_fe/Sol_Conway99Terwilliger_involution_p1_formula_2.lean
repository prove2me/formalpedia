-- Prove2me | solution 2 for Conway99Terwilliger.involution_p1_formula
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:13.016348+00:00
-- url     : https://prove2.me/submissions/76c6c678-a765-4a3f-84ee-fe07dab512e1

import Mathlib
import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger
theorem solution (p0 p1 q f : Nat)
    (hk2 : p0 + p1 + 2 * q = 7)
    (hf  : f = 1 + 2 * p0 * p0 + 2 * q) :
    p1 + f = 8 + 2 * p0 * p0 - p0 := by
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
