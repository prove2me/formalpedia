-- Prove2me | solution 2 for GaussianEllipticWickTuran.wick_complex_p3_r2_k3_k4_k5_ceilings
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:46:11.619851+00:00
-- url     : https://prove2.me/submissions/d07fa340-154d-4a27-99fd-306e4e49ff88

import Mathlib
import Definitions.hex_99.hex_e6.Def_GaussianEllipticWickTuran_9NCB4D

open GaussianEllipticWickTuran
theorem solution :
    -- Condition: beta * (8848/10000) > k/20 + (19/20)*(1 - beta)
    -- <-> beta * (8848 + 9500) > 500 * k + 9500 <-> beta * 18348 > 500 * k + 9500 (for beta = B/10000)
    -- <-> B * 18348 > (500 * k + 9500) * 10000
    (500 * 3 + 9500 : Int) * 10000 < 5996 * 18348 ∧
    (500 * 4 + 9500 : Int) * 10000 < 6268 * 18348 ∧
    (500 * 5 + 9500 : Int) * 10000 < 6541 * 18348 ∧
    5996 * 5 < 3 * 10000 ∧
    6268 * 25 < 16 * 10000 ∧
    6541 * 3 < 2 * 10000 := by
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
