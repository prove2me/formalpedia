-- Prove2me | solution 2 for D1Bound5.coherent_cpow_half_sq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:27:24.186698+00:00
-- url     : https://prove2.me/submissions/e083db97-a807-40f4-aaca-6ace0b7fafef

import Mathlib.Analysis.SpecialFunctions.Pow.Complex
theorem solution (z : ℂ) :
    (z ^ (1 / 2 : ℂ)) ^ (2 : ℕ) = z := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
