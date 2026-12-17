-- Prove2me | solution 1 for Sublemma.MO.mo_261948
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T23:58:49.333067+00:00
-- url     : https://prove2.me/submissions/c51fb4ee-0e5a-476e-b709-5d5b057d6ae1

import Mathlib

set_option autoImplicit false

theorem solution : ∀ (A : Type*) [CommRing A], IsNoetherianRing (PowerSeries A) →
    IsNoetherianRing (Polynomial A) := by
  intro A _ h
  have : IsNoetherianRing A :=
    isNoetherianRing_of_surjective (PowerSeries A) A (PowerSeries.constantCoeff (R := A))
      (fun a => ⟨PowerSeries.C a, by simp⟩)
  infer_instance
