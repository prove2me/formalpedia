-- Prove2me | solution 1 for Kyprianou.Ch05.driftIncrementBoundFromMonotoneV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T21:07:14.520071+00:00
-- url     : https://prove2.me/submissions/afb20914-95e0-41de-9ff7-8694349b81ba

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
set_option autoImplicit false
/-- Monotone remainder gives drift increment bound. -/
theorem solution
    (f : Real → Real) (d : Real) (h : Monotone (fun t => f t-d*t)) :
    ∀ s t : Real, s ≤ t → d*(t-s) ≤ f t-f s := by
  intro s t hst
  have hm := h hst
  dsimp at hm
  linarith
