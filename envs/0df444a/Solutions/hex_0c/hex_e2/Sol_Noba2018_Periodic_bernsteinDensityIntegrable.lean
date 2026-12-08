-- Prove2me | solution 1 for Noba2018.Periodic.bernsteinDensityIntegrable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:44:39.950463+00:00
-- url     : https://prove2.me/submissions/046d1d2e-691f-4e1b-b046-9ba044c271ab

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

open MeasureTheory Set
noncomputable section
set_option autoImplicit false

theorem solution (π : ℝ → ℝ) (η : Measure ℝ)
    (hanti : AntitoneOn π (Ioi 0))
    (hpos : ∃ x > 0, 0 < π x)
    (hrep : ∀ x > 0, π x = ∫ t in Ici (0:ℝ), Real.exp (-x*t) ∂η) :
    ∀ x : ℝ, 0 < x → IntegrableOn (fun t : ℝ => Real.exp (-x*t)) (Ici 0) η := by
  obtain ⟨x₀,hx₀,hp⟩ := hpos
  have intOfPos (x : ℝ) (hx : 0 < x) (hpx : 0 < π x) :
      IntegrableOn (fun t : ℝ => Real.exp (-x*t)) (Ici 0) η := by
    by_contra hn
    rw [hrep x hx, integral_undef hn] at hpx
    exact (lt_irrefl _) hpx
  intro x hx
  by_cases h : x ≤ x₀
  · exact intOfPos x hx (hp.trans_le (hanti hx hx₀ h))
  · have hb := intOfPos x₀ hx₀ hp
    refine hb.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem (μ := η) (measurableSet_Ici (a := (0:ℝ)))] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg (le_of_not_ge h)) ht

