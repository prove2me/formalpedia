-- Prove2me | solution 1 for QuantumIonChannels.T16_power_broadening_inequality
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:17:47.145841+00:00
-- url     : https://prove2.me/submissions/f75e5009-a52f-4025-b099-35cd8d050ea0

import Mathlib

theorem solution (A y : Int) (hA : A ≥ 0) (hy : y ≥ 0) :
    27 * A * (y * y) ≤ 4 * ((A + y) * (A + y) * (A + y)) := by
  nlinarith [mul_nonneg hA hy, sq_nonneg (y - 2 * A), mul_nonneg hy (sq_nonneg (y - 2 * A)), mul_nonneg hA (sq_nonneg (y - 2 * A))]
