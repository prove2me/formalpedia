-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.expNegMulLeOne
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T04:39:23.718789+00:00
-- url     : https://prove2.me/submissions/f1144d8b-a3a1-4609-ba67-8b5dfcd31bf5

import Mathlib
set_option autoImplicit false
theorem solution
    (lam t : Real) (hlam : 0 < lam) (ht : 0 ≤ t) :
    Real.exp (-lam * t) ≤ 1 := by
  have hneg : -lam * t ≤ 0 := by
    have h : 0 ≤ lam * t := mul_nonneg (le_of_lt hlam) ht
    linarith
  exact (Real.exp_le_one_iff.mpr hneg)
