-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.oneLipschitzGapFromDerivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:52:32.038837+00:00
-- url     : https://prove2.me/submissions/80e3c073-5baa-4f57-b02e-1e37f96aeab1

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic
open Set
set_option autoImplicit false

theorem solution (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, DifferentiableAt ℝ f x)
    (hD : ∀ x ∈ Ioo a b, 0 ≤ deriv f x ∧ deriv f x ≤ 1) :
    |f b-f a| ≤ b-a := by
  rcases hab.eq_or_lt with rfl|hlt
  · simp
  obtain ⟨z,hz,h⟩ := exists_deriv_eq_slope f hlt hc
    (fun z hz => (hd z hz).differentiableWithinAt)
  obtain ⟨h0,h1⟩ := hD z hz
  rw [h] at h0 h1
  have hp := sub_pos.mpr hlt
  have hz0 : 0 ≤ f b-f a := by simpa only [zero_mul] using (le_div_iff₀ hp).mp h0
  rw [abs_of_nonneg hz0]
  have H := (div_le_iff₀ hp).mp h1
  linarith
