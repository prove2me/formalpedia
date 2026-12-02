-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.survivalRateZeroV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T14:20:48.468649+00:00
-- url     : https://prove2.me/submissions/9ad9dfb8-70f3-43de-99b1-e8c4f1470d54

import Mathlib
set_option autoImplicit false
open Real MeasureTheory
open scoped ENNReal

theorem solution
    (s : Real) : Real.exp (-(0 : Real) * s) = 1 := by
  simp
