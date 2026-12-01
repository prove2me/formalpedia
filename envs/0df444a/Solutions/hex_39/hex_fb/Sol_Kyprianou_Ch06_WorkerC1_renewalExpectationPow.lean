-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.renewalExpectationPow
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T00:07:17.849728+00:00
-- url     : https://prove2.me/submissions/234917e7-a7f7-40e4-9dde-072da3bf385b

import Mathlib
set_option autoImplicit false

theorem solution (e : Nat → Real) (a : Real)
    (h0 : e 0 = 1) (hstep : ∀ i, e (i + 1) = e i * a) :
    ∀ i, e i = a ^ i := by
  intro i
  induction i with
  | zero =>
    simpa using h0
  | succ k ih =>
    rw [hstep k, ih, pow_succ]
