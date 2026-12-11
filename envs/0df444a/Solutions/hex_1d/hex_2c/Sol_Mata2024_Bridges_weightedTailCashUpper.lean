-- Prove2me | solution 1 for Mata2024.Bridges.weightedTailCashUpper
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T21:05:20.969756+00:00
-- url     : https://prove2.me/submissions/a4258e1b-84e4-4034-81ab-11039fd56946

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {A : Type} [MeasurableSpace A] (μ : Measure A)
    (w : A → ℝ) (hw : Measurable w) (h0 : ∀ a, 0 ≤ w a)
    (L R : A → ℝ≥0∞) (hL : Measurable L) (hR : Measurable R)
    (hl : (∫⁻ a, ENNReal.ofReal (w a)*L a ∂μ) < ⊤)
    (hr : (∫⁻ a, ENNReal.ofReal (w a)*R a ∂μ) < ⊤) (β : ℝ)
    (v : A → ℝ) (hv : Integrable (fun a => w a*v a) μ)
    (h : ∀ᵐ a ∂μ, (L a).toReal-β*(R a).toReal ≤ v a) :
    (∫⁻ a,ENNReal.ofReal (w a)*L a ∂μ).toReal-β*(∫⁻ a,ENNReal.ofReal (w a)*R a ∂μ).toReal ≤
      ∫ a,w a*v a ∂μ := by
  have mL : AEMeasurable (fun a => ENNReal.ofReal (w a)*L a) μ :=
    ((ENNReal.measurable_ofReal.comp hw).mul hL).aemeasurable
  have mR : AEMeasurable (fun a => ENNReal.ofReal (w a)*R a) μ :=
    ((ENNReal.measurable_ofReal.comp hw).mul hR).aemeasurable
  have eL := integral_toReal mL (ae_lt_top' mL hl.ne)
  have eR := integral_toReal mR (ae_lt_top' mR hr.ne)
  have iL := integrable_toReal_of_lintegral_ne_top mL hl.ne
  have iR := integrable_toReal_of_lintegral_ne_top mR hr.ne
  have cv : ∀ (M : A → ℝ≥0∞) a, (ENNReal.ofReal (w a) * M a).toReal = w a * (M a).toReal := by
    intro M a; rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (h0 a)]
  simp only [cv] at eL eR iL iR
  rw [← eL, ← eR, ← integral_const_mul, ← integral_sub iL (iR.const_mul β)]
  refine integral_mono_ae (iL.sub (iR.const_mul β)) hv ?_
  filter_upwards [h] with a ha
  have := mul_le_mul_of_nonneg_left ha (h0 a)
  show w a * (L a).toReal - β * (w a * (R a).toReal) ≤ w a * v a
  linarith [this, show w a * ((L a).toReal - β * (R a).toReal) = w a * (L a).toReal - β * (w a * (R a).toReal) by ring]
