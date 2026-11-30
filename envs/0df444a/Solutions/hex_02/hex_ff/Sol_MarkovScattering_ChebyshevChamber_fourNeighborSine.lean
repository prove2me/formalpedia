-- Prove2me | solution 1 for MarkovScattering.ChebyshevChamber.fourNeighborSine
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:21:08.751442+00:00
-- url     : https://prove2.me/submissions/007a1fc9-470b-4c95-8b46-5bfbc7d4c96b

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring

theorem solution
    (x y u v : ℝ) :
    Real.sin (x + u) * Real.sin y + Real.sin (x - u) * Real.sin y +
      Real.sin x * Real.sin (y + v) + Real.sin x * Real.sin (y - v) =
    (2 * Real.cos u + 2 * Real.cos v) * Real.sin x * Real.sin y := by
  simp only [Real.sin_add, Real.sin_sub]
  ring
