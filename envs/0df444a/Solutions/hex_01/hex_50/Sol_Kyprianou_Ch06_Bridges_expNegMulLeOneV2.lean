-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.expNegMulLeOneV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T08:25:05.508105+00:00
-- url     : https://prove2.me/submissions/3bb06f98-4f7a-432e-a660-2ae4949c1d51

import Mathlib
set_option autoImplicit false
theorem solution (q s : Real) (hq : 0 ≤ q) (hs : 0 ≤ s) : Real.exp (-q * s) ≤ 1 := by
  have hpos : 0 ≤ q * s := mul_nonneg hq hs
  have hneg : -q * s ≤ 0 := by
    rw [neg_mul]
    linarith
  exact Real.exp_le_one_iff.mpr hneg
