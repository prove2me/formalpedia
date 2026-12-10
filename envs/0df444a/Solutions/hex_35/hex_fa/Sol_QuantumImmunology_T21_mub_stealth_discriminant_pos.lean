-- Prove2me | solution 1 for QuantumImmunology.T21_mub_stealth_discriminant_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:34:02.778242+00:00
-- url     : https://prove2.me/submissions/b07afe9d-e70f-4983-a289-a35b883ac85b

import Mathlib.Tactic

theorem solution (alpha g d : Int)
    (ha : 0 < alpha) (hg : 0 < g) (hd : 2 ≤ d) :
    0 < (alpha - g) * (alpha - g) * d + 4 * (alpha * g) := by
  have := mul_nonneg (mul_self_nonneg (alpha - g)) (by omega : (0:Int) ≤ d)
  nlinarith [mul_pos ha hg]
