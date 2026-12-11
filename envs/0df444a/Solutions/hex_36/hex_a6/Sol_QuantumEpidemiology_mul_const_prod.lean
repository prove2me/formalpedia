-- Prove2me | solution 1 for QuantumEpidemiology.mul_const_prod
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:22:00.414649+00:00
-- url     : https://prove2.me/submissions/9a536fd8-a3fe-42ec-8f90-25ce823fbbb6

import Mathlib.Tactic

theorem solution (k1 k2 x y : Int) : (k1 * x) * (k2 * y) = (k1 * k2) * (x * y) := by ring
