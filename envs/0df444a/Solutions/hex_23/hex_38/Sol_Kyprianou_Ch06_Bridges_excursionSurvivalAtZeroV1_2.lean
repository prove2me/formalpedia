-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.excursionSurvivalAtZeroV1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:07:17.148551+00:00
-- url     : https://prove2.me/submissions/b426126c-8a95-47d7-9ca7-7c0f0fbd01eb

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.SetSemiring
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
theorem solution (q : Real) : ENNReal.ofReal (Real.exp (-q * ((0 : NNReal) : Real))) = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
