-- Prove2me | solution 1 for Mata2024.Bridges.independentExpStopOccupation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:42:21.550233+00:00
-- url     : https://prove2.me/submissions/21d9716c-707f-4fa9-a7b4-b923d1f3ec14

import Theorems.hex_a0.hex_17.Thm_Mata2024_Bridges_exponentialRealSurvival
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Classical
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false

theorem solution (α r C : ℝ) (hα : 0<α) (hr : 0<r) (hC : 0≤C)
    (F : ℝ≥0→ℝ) (hF : Measurable F) (hB : ∀ t,‖F t‖≤C) (T : ℝ≥0∞) :
    (∫ s, ∫ t in Ici (0:ℝ), if (t.toNNReal:ℝ≥0∞)<T ∧ t<s then Real.exp (-α*t)*F t.toNNReal else 0
      ∂volume ∂expMeasure r) =
    ∫ t in Ici (0:ℝ), if (t.toNNReal:ℝ≥0∞)<T then Real.exp (-(α+r)*t)*F t.toNNReal else 0 := by
  let ρ := expMeasure r
  letI : IsProbabilityMeasure ρ := isProbabilityMeasure_expMeasure hr
  let μ := (volume : Measure ℝ).restrict (Ici 0)
  let K (p : ℝ×ℝ) : ℝ :=
    if (p.2.toNNReal:ℝ≥0∞)<T ∧ p.2<p.1 then Real.exp (-α*p.2)*F p.2.toNNReal else 0
  have hmK : Measurable K := Measurable.ite
    ((measurableSet_lt (measurable_coe_nnreal_ennreal.comp measurable_snd.real_toNNReal) measurable_const).inter
      (measurableSet_lt measurable_snd measurable_fst))
    (((measurable_snd.const_mul (-α)).exp).mul (hF.comp measurable_snd.real_toNNReal)) measurable_const
  have hI : Integrable K (ρ.prod μ) := by
    have H : Integrable (fun t : ℝ => Real.exp (-α*t)) μ :=
      (integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_exp_mul_Ioi (neg_neg_of_pos hα) 0)
    refine ((H.mul_const C).comp_snd ρ).mono' hmK.aestronglyMeasurable ?_
    apply Eventually.of_forall
    intro p
    unfold K
    split_ifs
    · rw [norm_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hB _) (Real.exp_pos _).le
    · rw [norm_zero]
      exact mul_nonneg (Real.exp_pos _).le hC
  change (∫ s,∫ t,K (s,t) ∂μ ∂ρ)=_
  rw [integral_integral_swap hI]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Ici] with t ht
  change (∫ s,K (s,t) ∂ρ) = if (t.toNNReal:ℝ≥0∞)<T then _ else 0
  by_cases h : (t.toNNReal:ℝ≥0∞)<T
  · rw [if_pos h]
    have H : (fun s => K (s,t)) = (Ioi t).indicator (fun _ => Real.exp (-α*t)*F t.toNNReal) := by
      funext s
      by_cases hs : t<s <;> simp [K,h,hs]
    rw [H,integral_indicator measurableSet_Ioi,integral_const,measureReal_def,
      Measure.restrict_apply_univ,show ρ=expMeasure r from rfl,
      (Mata2024.Bridges.exponentialRealSurvival r hr).1 t ht,ENNReal.toReal_ofReal (Real.exp_pos _).le,
      smul_eq_mul,← mul_assoc,← Real.exp_add,show -r*t+ -α*t=-(α+r)*t by ring]
  · have H : (fun s => K (s,t)) = fun _ => 0 := by
      funext s; simp [K,h]
    rw [H,integral_zero,if_neg h]
