-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceRussianGameCorrectionAlgebraV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T04:23:16.765554+00:00
-- url     : https://prove2.me/submissions/1c9d3d8c-ce5e-417a-bff1-1f87b98d0074

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
set_option autoImplicit false

/-- The discounted arbitrary-barrier correction expressed in the original
coordinates of the Esscher martingale and the running maximum. -/
theorem solution (q φ t X M : ℝ) :
    Real.exp (-q*t + X) * Real.exp ((1-φ)*(M-X)) =
      Real.exp (φ*X - q*t) * Real.exp ((1-φ)*M) := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring
