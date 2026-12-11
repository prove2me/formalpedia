-- Prove2me | solution 1 for QuantumEpidemiology.T27_weyl_waterfilling_strict_unique
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:26:02.348612+00:00
-- url     : https://prove2.me/submissions/4875b4eb-ed89-452c-bc72-409781bc5117

import Mathlib

theorem solution (a1 a2 u1 u2 : Int)
    (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (b1 : a1 < u1) (b2 : a2 ≤ u2) :
    a1 * a1 + a2 * a2 < u1 * u1 + u2 * u2 := by
  nlinarith [mul_self_le_mul_self h2 b2, mul_self_lt_mul_self h1 b1]
