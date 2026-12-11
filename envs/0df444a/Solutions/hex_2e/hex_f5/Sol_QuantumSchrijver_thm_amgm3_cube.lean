-- Prove2me | solution 1 for QuantumSchrijver.thm_amgm3_cube
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:45:44.640424+00:00
-- url     : https://prove2.me/submissions/69d47a16-c83e-4bc1-8e3c-80ecfcd3662c

import Mathlib.Tactic
set_option autoImplicit false

theorem solution (x y z : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    27 * (x * (y * z)) ≤ (x + y + z) * (x + y + z) * (x + y + z) := by
  nlinarith [mul_nonneg hx (sq_nonneg (y - z)), mul_nonneg hy (sq_nonneg (x - z)), mul_nonneg hz (sq_nonneg (x - y)), sq_nonneg (x+y-2*z), sq_nonneg (x+z-2*y), sq_nonneg (y+z-2*x), mul_nonneg (add_nonneg hx hy) (sq_nonneg (x-y)), mul_nonneg (add_nonneg hy hz) (sq_nonneg (y-z)), mul_nonneg (add_nonneg hx hz) (sq_nonneg (x-z))]
