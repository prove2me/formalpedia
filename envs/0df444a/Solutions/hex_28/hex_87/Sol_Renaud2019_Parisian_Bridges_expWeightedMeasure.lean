-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.expWeightedMeasure
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T23:58:58.093327+00:00
-- url     : https://prove2.me/submissions/5323a301-b43a-4574-a890-578097948b33

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
set_option autoImplicit false

theorem solution (p θ : ℝ) (hp : 0 < p) (hθ : 0 < θ) :
    let ν := (volume.restrict (Ioi (0 : ℝ))).withDensity
      (fun y : ℝ => ENNReal.ofReal (p*Real.exp (-θ*y)))
    IsFiniteMeasure ν ∧
    (∀ᵐ y ∂ν, 0 < y) ∧ (∀ c ≥ 0, 0 < ν (Ioi c)) ∧
    (∀ H : ℝ → ℝ,
      (Integrable H ν ↔ IntegrableOn (fun y => Real.exp (-θ*y)*H y) (Ioi 0)) ∧
      (∫ y, H y ∂ν) = p*(∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*H y)) := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let w (y : ℝ) := p*Real.exp (-θ*y)
  let d (y : ℝ) := ENNReal.ofReal (w y)
  let ν := μ.withDensity d
  have hw (y : ℝ) : 0 < w y := mul_pos hp (Real.exp_pos _)
  have hc : Continuous w := by unfold w; fun_prop
  have hm : Measurable d := hc.measurable.ennreal_ofReal
  have hf : ∀ᵐ y ∂μ, d y < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hd (y : ℝ) : (d y).toReal = w y := ENNReal.toReal_ofReal (hw y).le
  have hI : Integrable w μ := (exp_neg_integrableOn_Ioi 0 hθ).const_mul p
  have hFin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [show ν = μ.withDensity d from rfl, withDensity_apply _ MeasurableSet.univ]
    simp only [Measure.restrict_univ]
    exact lt_of_le_of_ne le_top ((lintegral_ofReal_ne_top_iff_integrable
      (hc.measurable.aestronglyMeasurable) (Eventually.of_forall fun y => (hw y).le)).2 hI)
  have hAe : ∀ᵐ y ∂ν, 0 < y :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioi).filter_mono
      ((withDensity_absolutelyContinuous μ d).ae_le)
  have hTail (c : ℝ) (hc0 : 0 ≤ c) : 0 < ν (Ioi c) := by
    rw [show ν = μ.withDensity d from rfl, withDensity_apply _ measurableSet_Ioi,
      show μ = volume.restrict (Ioi (0 : ℝ)) from rfl,
      Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi hc0)]
    rw [lintegral_pos_iff_support hm]
    have hs : Function.support d = univ := eq_univ_of_forall fun y => (ENNReal.ofReal_pos.mpr (hw y)).ne'
    rw [hs, Measure.restrict_apply_univ, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  refine ⟨hFin,hAe,hTail,?_⟩
  intro H
  constructor
  · change Integrable H ν ↔ IntegrableOn (fun y => Real.exp (-θ*y)*H y) (Ioi 0)
    rw [show ν = μ.withDensity d from rfl, integrable_withDensity_iff_integrable_smul' hm hf]
    simp only [hd, smul_eq_mul, w, mul_assoc]
    exact integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hp.ne') _
  · change (∫ y, H y ∂ν) = p*(∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*H y)
    rw [show ν = μ.withDensity d from rfl, integral_withDensity_eq_integral_toReal_smul hm hf]
    simp only [hd, smul_eq_mul, w, mul_assoc, integral_const_mul, μ]
