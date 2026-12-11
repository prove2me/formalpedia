-- Prove2me | solution 1 for FiniteEnergyPlane.eq_mul_exp_integral_of_hasDerivAt_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T16:12:32.038883+00:00
-- url     : https://prove2.me/submissions/da0e9f3c-1822-4e66-a739-559d5dbda0e9

import Mathlib

theorem solution {f d : ℝ → ℝ}
    (hf : ∀ s, HasDerivAt f (d s * f s) s) (hd : Continuous d) (T : ℝ) :
    f T = f 0 * Real.exp (∫ s in (0 : ℝ)..T, d s) := by
  set g : ℝ → ℝ := fun t => f t * Real.exp (-∫ s in (0:ℝ)..t, d s) with hg
  have hI : ∀ t, HasDerivAt (fun t => ∫ s in (0:ℝ)..t, d s) (d t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hd.intervalIntegrable _ _)
      (hd.stronglyMeasurableAtFilter _ _) hd.continuousAt
  have hg' : ∀ t, HasDerivAt g 0 t := by
    intro t
    have h1 := ((hI t).neg).exp
    have h2 := (hf t).mul h1
    refine (h2.congr_deriv (by simp only [Pi.neg_apply]; ring)).congr_of_eventuallyEq ?_ 
    exact Filter.Eventually.of_forall (fun x => by simp [hg])
  have hc : g T = g 0 := is_const_of_deriv_eq_zero (fun t => (hg' t).differentiableAt) (fun t => (hg' t).deriv) T 0
  have h0 : g 0 = f 0 := by simp [hg]
  have : f T = g T * Real.exp (∫ s in (0:ℝ)..T, d s) := by
    simp only [hg]; rw [mul_assoc, ← Real.exp_add]; simp
  rw [this, hc, h0]
