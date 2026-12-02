-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.ExpNegMulENNRealPosV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T13:53:29.618086+00:00
-- url     : https://prove2.me/submissions/ed4bb6ca-4ac5-41b4-bfb9-0e172bc44109

import Mathlib.Analysis.Complex.Exponential
open ENNReal
set_option autoImplicit false

theorem solution (q t : Real) : 0 < ENNReal.ofReal (Real.exp (-(q * t))) := by
  apply ENNReal.ofReal_pos.mpr
  exact Real.exp_pos _
