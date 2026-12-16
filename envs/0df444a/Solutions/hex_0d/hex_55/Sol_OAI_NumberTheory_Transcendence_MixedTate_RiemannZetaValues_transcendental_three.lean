-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.MixedTate.RiemannZetaValues.transcendental_three
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T09:13:55.11323+00:00
-- url     : https://prove2.me/submissions/b7cf5efe-a1ab-4477-95ef-bc109b249f1f

import Theorems.hex_29.hex_ad.Thm_OAI_NumberTheory_Transcendence_MixedTate_Hoffman_algebraicIndependent_pi_oddZeta
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

open OAI.NumberTheory.Transcendence.MixedTate in
theorem solution : Transcendental ℚ (riemannZeta 3) := by
  have h := Hoffman.algebraicIndependent_pi_oddZeta.transcendental (some 0)
  have h' := h.restrictScalars (algebraMap ℚ (algebraicClosure ℚ ℂ)).injective
  simpa using h'
