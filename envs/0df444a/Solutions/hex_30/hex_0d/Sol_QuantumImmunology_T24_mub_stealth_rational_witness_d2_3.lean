-- Prove2me | solution 3 for QuantumImmunology.T24_mub_stealth_rational_witness_d2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:46.934905+00:00
-- url     : https://prove2.me/submissions/c7d14bcb-3fd5-43bd-a544-518828ed3978

import Mathlib
theorem solution :
    let alpha2 := (4 : Int)
    let g2 := (3 : Int)
    let d := (2 : Int)
    let p4 := (3 : Int) -- p = 3/4
    -- d*alpha2*p4^2 - 4*d*(alpha2 - g2)*p4 - 16*g2 = 0
    d * alpha2 * (p4 * p4) - 4 * d * (alpha2 - g2) * p4 - 16 * g2 = 0 := by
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
