-- Prove2me | solution 1 for e7_hsep_normalized_finite_measures
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:41:31.003133+00:00
-- url     : https://prove2.me/submissions/8f00c1cb-ca16-48df-8df2-d341bc0871e2

import Mathlib
set_option autoImplicit false
open MeasureTheory Set Finset Real
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution{E V : Type*} [MeasurableSpace E] [Nonempty E]
    [FunLike V E ℝ] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : Submodule ℝ V)
    (hsep : ∀ (ν₁ ν₂ : Measure E), IsProbabilityMeasure ν₁ →
      IsProbabilityMeasure ν₂ →
      (∀ f : L, (∫ x, (f.val : E → ℝ) x ∂ν₁) =
        ∫ x, (f.val : E → ℝ) x ∂ν₂) → ν₁ = ν₂)
    (μ ν : MeasureTheory.FiniteMeasure E)
    (hμ : μ ≠ 0) (hν : ν ≠ 0)
    (hmass : μ.mass = ν.mass)
    (hraw : ∀ f : L,
      (∫ x, (f.val : E → ℝ) x ∂μ.toMeasure) =
        ∫ x, (f.val : E → ℝ) x ∂ν.toMeasure) :
    μ.toMeasure = ν.toMeasure := by
  have hm0 : μ.mass ≠ 0 := (MeasureTheory.FiniteMeasure.mass_nonzero_iff μ).mpr hμ
  set c : ENNReal := ((μ.mass : NNReal) : ENNReal)⁻¹ with hc
  have hm0' : ((μ.mass : NNReal) : ENNReal) ≠ 0 := by exact_mod_cast hm0
  have hcne : c ≠ 0 := by simp [hc]
  have hctop : c ≠ ⊤ := by rw [hc, ne_eq, ENNReal.inv_eq_top]; exact hm0'
  have hμu : μ.toMeasure Set.univ = (μ.mass : ENNReal) := (MeasureTheory.FiniteMeasure.ennreal_mass).symm
  have hνu : ν.toMeasure Set.univ = (μ.mass : ENNReal) := by
    rw [hmass]; exact (MeasureTheory.FiniteMeasure.ennreal_mass).symm
  have hP1 : IsProbabilityMeasure (c • μ.toMeasure) := by
    constructor
    rw [Measure.smul_apply, hμu, smul_eq_mul, hc, ENNReal.inv_mul_cancel hm0' ENNReal.coe_ne_top]
  have hP2 : IsProbabilityMeasure (c • ν.toMeasure) := by
    constructor
    rw [Measure.smul_apply, hνu, smul_eq_mul, hc, ENNReal.inv_mul_cancel hm0' ENNReal.coe_ne_top]
  have heq := hsep _ _ hP1 hP2 (fun f => by
    rw [integral_smul_measure, integral_smul_measure, hraw f])
  have := congrArg (fun m : Measure E => c⁻¹ • m) heq
  simp only [smul_smul, ENNReal.inv_mul_cancel hcne hctop, one_smul] at this
  exact this
