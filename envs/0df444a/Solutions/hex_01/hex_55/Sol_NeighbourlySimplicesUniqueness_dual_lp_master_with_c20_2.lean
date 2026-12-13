-- Prove2me | solution 2 for NeighbourlySimplicesUniqueness.dual_lp_master_with_c20
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:01.033712+00:00
-- url     : https://prove2.me/submissions/71befdb5-acc9-4df2-81e8-119c1ad89241

import Mathlib
theorem solution
    (m t e H b z Ep m2 rho sigma sigma_m Jtot cmark c2_2 c20 r r2 n Delta pen15 : Int)
    (hH : H ≥ 0) (hz : z ≥ 0) (hm2 : m2 ≥ 0) (hrho : rho ≥ 0)
    (hsig : sigma ≥ 0) (hsigm : sigma_m ≥ 0) (hJ : Jtot ≥ 0)
    (hn : n = 2 * m + 3 * t + 2 * e + H + b + z)
    (hD : 2 * Delta = 2 * m + 2 * t + m2 + 2 * Ep)
    (hC1 : 15 * b + 90 * z + 15 * e + 25 * H + 10 * rho + 12 * sigma + 12 * sigma_m + 5 * Jtot + 180 * r ≤ 30 * m + pen15)
    (hC23 : 3 * b + e + H + 2 * m ≤ rho + sigma + sigma_m + Jtot + 4 * cmark + 4 * c2_2 + 4 * c20 + 16 * r2)
    (hC4 : c2_2 ≤ m2)
    (hC7 : e ≤ Ep + 2 * r2)
    (hC8 : 3 * e + 2 * cmark ≤ 10 * Ep + 6 * r2) :
    24 * n + 180 * r - 108 * r2 ≤ 72 * Delta + 12 * c20 + pen15 := by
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
