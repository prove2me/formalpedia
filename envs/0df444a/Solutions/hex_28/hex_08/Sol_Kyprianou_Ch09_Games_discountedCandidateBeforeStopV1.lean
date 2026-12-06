-- Prove2me | solution 1 for Kyprianou.Ch09.Games.discountedCandidateBeforeStopV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T18:42:43.398485+00:00
-- url     : https://prove2.me/submissions/14f95ad3-76f6-472b-b21e-aa1274dcd70f

import Definitions.hex_d3.hex_d2.Def_Kyprianou_Ch09_SourceVerification

set_option autoImplicit false
open Kyprianou.Ch09.B1
open scoped NNReal

/-- Evaluating the candidate process no later than its stopping time
evaluates the unstopped candidate, including in the case of equality. -/
theorem solution {Ω : Type}
    (X : ℝ≥0 → Ω → ℝ) (v : ℝ → ℝ)
    (q x : ℝ) (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (w : Ω)
    (h : (t : WithTop ℝ≥0) ≤ τ w) :
    stoppedDiscountedValue X v q x τ t w =
      Real.exp (-q * (t : ℝ)) * v (x + X t w) := by
  unfold stoppedDiscountedValue
  split
  next hh =>
    have he : τ w = (t : WithTop ℝ≥0) := le_antisymm hh h
    simp only [he]
  next => rfl
