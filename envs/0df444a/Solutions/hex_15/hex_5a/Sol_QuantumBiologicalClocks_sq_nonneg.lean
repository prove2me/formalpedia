-- Prove2me | solution 1 for QuantumBiologicalClocks.sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:08:45.316131+00:00
-- url     : https://prove2.me/submissions/7fbcbc50-b646-4629-8e69-be33cc191969

import Mathlib.Algebra.Order.Ring.Int
theorem solution (x : Int) : 0 ≤ x * x := mul_self_nonneg x
