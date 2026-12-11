-- Prove2me | solution 1 for QuantumEpigenetics.T31_yamanaka_reset_speed_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:01:37.233683+00:00
-- url     : https://prove2.me/submissions/8190ab5e-4e49-4228-806e-7f75adeb4658

import Mathlib.Tactic

theorem solution (p S : Int) : 4 * (p * (S - p)) ≤ S * S := by nlinarith [sq_nonneg (S - 2 * p)]
