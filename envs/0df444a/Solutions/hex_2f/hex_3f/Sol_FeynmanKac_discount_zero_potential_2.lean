-- Prove2me | solution 2 for FeynmanKac.discount_zero_potential
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:20:51.165573+00:00
-- url     : https://prove2.me/submissions/c7d18bb0-2240-493e-aee9-a5d79b64f39f

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
theorem solution (t s : ℝ) :
    Real.exp (-(∫ r in t..s, (0 : ℝ))) = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
