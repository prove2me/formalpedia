-- Prove2me | solution 1 for Noba2021.Bridges.centeredPerturbationTaylorBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:29:34.486604+00:00
-- url     : https://prove2.me/submissions/22f35a83-54f4-47c7-a4d9-45590ac32a77

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set
set_option autoImplicit false

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : ℝ → ℝ)
    (x d C : ℝ) (hC : 0 ≤ C) (hf : Measurable f)
    (hI : Integrable (fun y : ℝ => y) μ) (hE : ∫ y, y ∂μ = 0)
    (hQ : Integrable (fun y : ℝ => y^2) μ)
    (h : ∀ y, |f (x+y)-f x-d*y| ≤ C*y^2) :
    |(∫ y, f (x+y) ∂μ)-f x| ≤ C*(∫ y, y^2 ∂μ) := by
  let R (y : ℝ) := f (x+y)-f x-d*y
  have hm : Measurable R := ((hf.comp (measurable_const.add measurable_id)).sub measurable_const).sub
    (measurable_const.mul measurable_id)
  have hR : Integrable R μ := by
    refine (hQ.const_mul C).mono' hm.aestronglyMeasurable ?_
    exact Eventually.of_forall (fun y => by simpa only [Real.norm_eq_abs,R] using h y)
  have hD : Integrable (fun y : ℝ => d*y) μ := hI.const_mul d
  have he (y : ℝ) : f (x+y) = (R y+f x)+d*y := by dsimp [R]; ring
  have hF : Integrable (fun y => f (x+y)) μ := by
    exact ((hR.add (integrable_const (f x))).add hD).congr
      (Eventually.of_forall (fun y => (he y).symm))
  have hform : (∫ y, R y ∂μ) = (∫ y, f (x+y) ∂μ)-f x := by
    have H := integral_sub (f := fun y => f (x+y)-f x) (g := fun y => d*y)
      (hF.sub (integrable_const (f x))) hD
    change (∫ y, R y ∂μ) = (∫ y, f (x+y)-f x ∂μ)-(∫ y, d*y ∂μ) at H
    rw [H,integral_sub hF (integrable_const (f x)),
      integral_const,probReal_univ,one_smul,integral_const_mul,hE,mul_zero,sub_zero]
  have hh := norm_integral_le_of_norm_le (f:=R) (hQ.const_mul C) (Eventually.of_forall (fun y => by
    simpa only [Real.norm_eq_abs,R] using h y))
  rwa [Real.norm_eq_abs,hform,integral_const_mul] at hh
