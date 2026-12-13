-- Prove2me | solution 2 for FrontierF132.unified_grand_hybrid_det
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:53.913898+00:00
-- url     : https://prove2.me/submissions/db9ab4a2-a550-492f-9dd4-f21a02b22f72

import Mathlib
theorem solution :
    let qprod : Nat := 2 ^ 10 * 5 * 4 * 6
    let term_2 : Nat := 10 * (2 ^ 9 * 5 * 4 * 6)
    let term_c5 : Nat := 6 * (2 ^ 10 * 4 * 6)
    let term_k4 : Nat := 3 * (2 ^ 10 * 5 * 6)
    let term_k6 : Nat := 5 * (2 ^ 10 * 5 * 4)
    let delta := term_2 + term_c5 + term_k4 + term_k6
    qprod = 122880 ∧ delta = 956416 ∧ (2 ^ 10 * 934 : Nat) = 956416 := by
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
