-- Prove2me | solution 1 for QuantumAllostery.T06_model1A_bound_hill_strictly_above_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:14:31.941933+00:00
-- url     : https://prove2.me/submissions/e60b854e-0d3b-45ba-af57-cdf49bfba514

import Theorems.hex_50.hex_8a.Thm_QuantumAllostery_mul_pos_int

open QuantumAllostery

theorem solution (x R : Int) (hx : 0 < x) (hR : 0 < R) :
    0 < R * x ∧ 0 < (1 + R + x) * (1 + 2 * R + x) := by
  refine ⟨mul_pos_int hR hx, mul_pos_int (by omega) (by omega)⟩
