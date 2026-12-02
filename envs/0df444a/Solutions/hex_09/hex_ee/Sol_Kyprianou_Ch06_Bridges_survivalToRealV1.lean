-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.survivalToRealV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T14:20:35.015232+00:00
-- url     : https://prove2.me/submissions/18f5a260-9ecd-4805-b102-70cef3f67168

import Mathlib
set_option autoImplicit false
open Real MeasureTheory
open scoped ENNReal

theorem solution
    (q s : Real) : (ENNReal.ofReal (Real.exp (-q * s))).toReal = Real.exp (-q * s) := by
  rw [ENNReal.toReal_ofReal (Real.exp_nonneg _)]
