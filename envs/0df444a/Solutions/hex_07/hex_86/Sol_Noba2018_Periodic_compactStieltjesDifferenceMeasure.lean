-- Prove2me | solution 1 for Noba2018.Periodic.compactStieltjesDifferenceMeasure
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:27:23.264045+00:00
-- url     : https://prove2.me/submissions/e0a248ea-416a-4b19-8146-c8b889492806

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic
import Theorems.hex_71.hex_73.Thm_Noba2018_Periodic_stieltjesDifferenceKernel

open Noba2018.Periodic

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
set_option autoImplicit false

/-- Pushing the compact Stieltjes measure forward by `(1-u)/u` gives the finite
positive-frequency resolvent measure for its divided difference. -/
theorem solution {A : Type*} [MeasurableSpace A] (ν : Measure A) [IsFiniteMeasure ν]
    (u : A → ℝ) (hu : Measurable u) (huI : ∀ a, u a ∈ Icc (0:ℝ) 1)
    (hNo : ν {a | u a = 1} = 0)
    (R : ℝ → ℝ) (c α : ℝ) (hα : 0 < α)
    (hR : ∀ s > 0, R s = c + ∫ a, (1+(s-1)*u a)⁻¹ ∂ν) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ (Iic 0) = 0 ∧
      ∀ s > 0, s ≠ α →
        (R s-R α)/(s-α) = -(∫ t in Ioi (0 : ℝ), (s+t)⁻¹ ∂μ) := by
  let w (s : ℝ) (a : A) := (1+(s-1)*u a)⁻¹
  let B : Set A := u ⁻¹' Ioo 0 1
  let τ (a : A) := (1-u a)/u a
  let f (a : A) := ENNReal.ofReal (B.indicator (w α) a)
  let ν' := ν.withDensity f
  let μ := ν'.map τ
  have hw (s : ℝ) : Measurable (w s) := by unfold w; fun_prop
  have hτ : Measurable τ := by unfold τ; fun_prop
  have hB : MeasurableSet B := hu measurableSet_Ioo
  have hf : Measurable f := ENNReal.measurable_ofReal.comp ((hw α).indicator hB)
  have hτp {a : A} (ha : a ∈ B) : 0 < τ a := div_pos (sub_pos.mpr ha.2) ha.1
  have hwle (s : ℝ) (hs : 0 < s) (a : A) : 0 ≤ w s a ∧ w s a ≤ (min 1 s)⁻¹ := by
    have hden : min 1 s ≤ 1+(s-1)*u a := by
      by_cases h : s ≤ 1
      · rw [min_eq_right h]
        nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (huI a).2)]
      · rw [min_eq_left (le_of_not_ge h)]
        exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (huI a).1)
    have hp : 0 < min 1 s := lt_min zero_lt_one hs
    exact ⟨inv_nonneg.mpr (hp.le.trans hden), inv_le_inv₀ (hp.trans_le hden) hp |>.2 hden⟩
  have hI (s : ℝ) (hs : 0 < s) : Integrable (w s) ν := by
    apply (integrable_const ((min 1 s)⁻¹) (μ := ν)).mono' (hw s).aestronglyMeasurable
    exact Eventually.of_forall fun a => by
      rw [Real.norm_of_nonneg (hwle s hs a).1]
      exact (hwle s hs a).2
  haveI : IsFiniteMeasure ν' := by
    apply isFiniteMeasure_withDensity
    apply ne_of_lt
    calc
      (∫⁻ a, f a ∂ν) ≤ ∫⁻ _ : A, ENNReal.ofReal ((min 1 α)⁻¹) ∂ν := by
        apply lintegral_mono
        intro a
        apply ENNReal.ofReal_le_ofReal
        by_cases ha : a ∈ B
        · simpa only [indicator_of_mem ha] using (hwle α hα a).2
        · simp only [indicator_of_notMem ha]
          exact inv_nonneg.mpr (le_min zero_le_one hα.le)
      _ < ⊤ := by simp [lintegral_const, ENNReal.mul_lt_top, measure_lt_top]
  haveI : IsFiniteMeasure μ := ν'.isFiniteMeasure_map τ
  have hμ : μ (Iic 0) = 0 := by
    rw [Measure.map_apply hτ measurableSet_Iic, withDensity_apply_eq_zero hf]
    have he : {a | f a ≠ 0} ∩ (τ ⁻¹' Iic 0) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      have haB : a ∉ B := fun h => (not_le_of_gt (hτp h)) ha.2
      exact ha.1 (by simp [f, indicator_of_notMem haB])
    rw [he,measure_empty]
  refine ⟨μ,inferInstance,hμ,?_⟩
  intro s hs hsa
  have hμae : ∀ᵐ t ∂μ, t ∈ Ioi (0:ℝ) := by
    rw [ae_iff]
    have he : {a : ℝ | ¬ a ∈ Ioi (0 : ℝ)} = Iic 0 := by ext a; simp [not_lt]
    rw [he]
    exact hμ
  have hweight (a : A) : (f a).toReal = B.indicator (w α) a := by
    apply ENNReal.toReal_ofReal
    by_cases ha : a ∈ B
    · simpa [ha] using (hwle α hα a).1
    · simp [ha]
  have hmap : (∫ t in Ioi (0 : ℝ), (s+t)⁻¹ ∂μ) = ∫ a, B.indicator (w α) a*(s+τ a)⁻¹ ∂ν := by
    calc
      _ = ∫ t, (s+t)⁻¹ ∂μ := by
        have he : Ioi (0 : ℝ) =ᵐ[μ] (univ : Set ℝ) := eventuallyEq_univ.mpr hμae
        change (∫ t, (s+t)⁻¹ ∂μ.restrict (Ioi 0)) = ∫ t, (s+t)⁻¹ ∂μ
        rw [Measure.restrict_congr_set he, Measure.restrict_univ]
      _ = ∫ a, (s+τ a)⁻¹ ∂ν' := integral_map hτ.aemeasurable (by fun_prop)
      _ = _ := by
        rw [integral_withDensity_eq_integral_toReal_smul hf (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        simp only [hweight, smul_eq_mul]
  rw [hR s hs,hR α hα,hmap, ← integral_neg]
  have hc : (c+(∫ a, w s a ∂ν))-(c+(∫ a, w α a ∂ν)) = ∫ a, w s a-w α a ∂ν := by
    rw [integral_sub (hI s hs) (hI α hα)]
    ring
  rw [hc, div_eq_mul_inv, ← integral_mul_const]
  apply integral_congr_ae
  have hN : ∀ᵐ a ∂ν, u a ≠ 1 := by
    rw [ae_iff]
    simpa only [not_not] using hNo
  filter_upwards [hN] with a ha
  have hwD := stieltjesDifferenceKernel α s (u a) hα hs hsa (huI a)
  simp only [one_div] at hwD
  change (w s a-w α a)/(s-α) = -(B.indicator (w α) a*(s+τ a)⁻¹)
  change (w s a-w α a)/(s-α) = _ at hwD
  rw [hwD]
  by_cases ha0 : u a = 0
  · have hb : a ∉ B := fun hb => (ne_of_gt hb.1) ha0
    simp [ha0,hb]
  · have hb : a ∈ B := ⟨lt_of_le_of_ne (huI a).1 (Ne.symm ha0),
        lt_of_le_of_ne (huI a).2 ha⟩
    simp [ha0,hb,τ,w,div_eq_mul_inv]

