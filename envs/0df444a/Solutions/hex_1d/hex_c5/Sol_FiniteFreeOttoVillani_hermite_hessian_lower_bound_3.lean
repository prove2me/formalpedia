-- Prove2me | solution 1 for FiniteFreeOttoVillani.hermite_hessian_lower_bound_3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T17:59:41.403708+00:00
-- url     : https://prove2.me/submissions/547e36f1-965a-423e-a8e7-d42f8d4ffde1

import Theorems.hex_50.hex_2d.Thm_FiniteFreeOttoVillani_sq_nonneg

open FiniteFreeOttoVillani

theorem solution (gamma v1 v2 v3 w12 w13 w23 : Int)
    (h12 : 0 ≤ w12) (h13 : 0 ≤ w13) (h23 : 0 ≤ w23) :
    gamma * (v1 * v1 + v2 * v2 + v3 * v3)
      ≤ gamma * (v1 * v1 + v2 * v2 + v3 * v3)
        + w12 * ((v1 - v2) * (v1 - v2))
        + w13 * ((v1 - v3) * (v1 - v3))
        + w23 * ((v2 - v3) * (v2 - v3)) := by
  have t1 : 0 ≤ w12 * ((v1 - v2) * (v1 - v2)) := Int.mul_nonneg h12 (sq_nonneg _)
  have t2 : 0 ≤ w13 * ((v1 - v3) * (v1 - v3)) := Int.mul_nonneg h13 (sq_nonneg _)
  have t3 : 0 ≤ w23 * ((v2 - v3) * (v2 - v3)) := Int.mul_nonneg h23 (sq_nonneg _)
  omega
