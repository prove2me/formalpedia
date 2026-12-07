-- Prove2me | solution 1 for Kyprianou.Ch10.Round9.population_density_integrates_to_one
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T16:44:48.816798+00:00
-- url     : https://prove2.me/submissions/060ef5ea-6aa9-41da-8be2-9e72b54017c0

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- The population Doob density of the survival-conditioned law has total mass one, because the scaled population is a martingale with initial value x. -/
theorem solution :
    ∀ {Ω : Type*} [MeasurableSpace Ω]
      (Y : Kyprianou.Ch10.CSBPRaw Ω) (ρ : ℝ) (x t : Kyprianou.Ch10.Time),
      0 < x →
      Integrable (fun ω : Ω =>
        Real.exp (ρ * (t : ℝ)) * (Y.process t ω).toReal / (x : ℝ)) (Y.law x) →
      (∫ ω, Real.exp (ρ * (t : ℝ)) * (Y.process t ω).toReal ∂ Y.law x) = (x : ℝ) →
      (∫⁻ ω, Kyprianou.Ch10.StageDConditioning.populationDensity Y ρ x t ω ∂ Y.law x) = 1 := by
  intro Ω _ Y ρ x t hx hinterg hE
  have hx' : (0 : ℝ) < (x : ℝ) := NNReal.coe_pos.mpr hx
  have hnonneg : 0 ≤ (fun ω : Ω =>
      Real.exp (ρ * (t : ℝ)) * (Y.process t ω).toReal / (x : ℝ)) := by
    intro ω
    have h1 : (0 : ℝ) ≤ Real.exp (ρ * (t : ℝ)) := (Real.exp_pos _).le
    have h2 : (0 : ℝ) ≤ (Y.process t ω).toReal := ENNReal.toReal_nonneg
    exact div_nonneg (mul_nonneg h1 h2) hx'.le
  have hnn : 0 ≤ᵐ[Y.law x] (fun ω : Ω =>
      Real.exp (ρ * (t : ℝ)) * (Y.process t ω).toReal / (x : ℝ)) :=
    Filter.Eventually.of_forall hnonneg
  have hkey := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hinterg hnn
  have hdens : ∀ ω : Ω,
      Kyprianou.Ch10.StageDConditioning.populationDensity Y ρ x t ω =
        ENNReal.ofReal
          (Real.exp (ρ * (t : ℝ)) * (Y.process t ω).toReal / (x : ℝ)) := by
    intro ω
    rfl
  have hlin :
      (∫⁻ ω, Kyprianou.Ch10.StageDConditioning.populationDensity Y ρ x t ω ∂ Y.law x) =
        (∫⁻ ω, ENNReal.ofReal
          (Real.exp (ρ * (t : ℝ)) * (Y.process t ω).toReal / (x : ℝ)) ∂ Y.law x) :=
    MeasureTheory.lintegral_congr hdens
  have hint : (∫ ω, (fun ω : Ω =>
      Real.exp (ρ * (t : ℝ)) * (Y.process t ω).toReal / (x : ℝ)) ω ∂ Y.law x) = 1 := by
    rw [MeasureTheory.integral_div]
    rw [hE]
    exact div_self (ne_of_gt hx')
  have h1 : (∫⁻ ω,
      Kyprianou.Ch10.StageDConditioning.populationDensity Y ρ x t ω ∂ Y.law x) =
      ENNReal.ofReal (∫ ω,
        (fun ω : Ω =>
          Real.exp (ρ * (t : ℝ)) * (Y.process t ω).toReal / (x : ℝ)) ω ∂ Y.law x) := by
    rw [hlin, hkey]
  rw [h1, hint]
  simp
