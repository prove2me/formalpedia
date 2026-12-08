-- Prove2me | solution 1 for id_law_h04a_input_packaging
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-08T03:31:02.095037+00:00
-- url     : https://prove2.me/submissions/5f41f7a6-2354-47de-bf31-341b76f3efa9

import Theorems.hex_f9.hex_21.Thm_id_law_laplace_iteratedConv
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_15.hex_a5.Def_LeanLevy_Levy_InfiniteDivisible
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Data.ENNReal.Real

open MeasureTheory MeasureTheory.Measure ENNReal
open Filter Topology Kyprianou.Ch10
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Step 0 (banked from Block-E probe, verbatim modulo two unused `have`s):
`n • (1 - Lₙ θ) → v θ` along `φ`, by squeezing with `y = (Lₙ θ).toReal → 1`. -/
lemma step0_limit (μ : Measure ℝ≥0) [IsProbabilityMeasure μ]
    (μₙ : ℕ → Measure ℝ≥0) (hμ : ∀ n, IsProbabilityMeasure (μₙ n))
    (hroot : ∀ n, 0 < n → μ = (μₙ n).iteratedConv n)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (θ : ℝ≥0) :
    Tendsto (fun n => (φ n : ℝ) * (1 - (∫⁻ z : ℝ≥0,
        ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂(μₙ (φ n))).toReal))
      atTop (𝓝 (-Real.log (∫⁻ z : ℝ≥0,
        ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂μ).toReal)) := by
  have hf : Measurable (fun z : ℝ≥0 =>
      ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ)))) := by
    measurability
  have hf_le_one : ∀ z : ℝ≥0,
      ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ≤ 1 := by
    intro z
    have h : Real.exp (-(θ : ℝ) * (z : ℝ)) ≤ 1 := by
      have h2 := Real.exp_monotone (show -(θ : ℝ) * (z : ℝ) ≤ 0 from
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr θ.2) z.2)
      simpa using h2
    calc ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ)))
        ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal h
      _ = 1 := ENNReal.ofReal_one
  have hf_pos : ∀ z : ℝ≥0, 0 < ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) :=
    fun z => ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have hL_pos : 0 < ∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂μ := by
    rw [lintegral_pos_iff_support hf]
    have hsup : Function.support (fun z : ℝ≥0 =>
        ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ)))) = Set.univ :=
      Set.eq_univ_of_forall (fun z => (hf_pos z).ne')
    rw [hsup]
    simp
  have hL_le : (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂μ) ≤ 1 := by
    calc (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂μ)
        ≤ ∫⁻ _ : ℝ≥0, (1 : ℝ≥0∞) ∂μ := lintegral_mono (fun z => hf_le_one z)
      _ = μ Set.univ := lintegral_one
      _ = 1 := measure_univ
  have hL_ne : (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top hL_le
  have hpow : ∀ m, 0 < m →
      ((∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂(μₙ m)).toReal) ^ m
        = (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂μ).toReal := by
    intro m hm
    haveI := hμ m
    have h1 := id_law_laplace_iteratedConv (μₙ m) m θ
    rw [← hroot m hm] at h1
    rw [← ENNReal.toReal_pow, h1]
  have hy : ∀ m, 0 < (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂(μₙ m)).toReal
      ∧ (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂(μₙ m)).toReal ≤ 1 := by
    intro m
    haveI := hμ m
    have hpos : 0 < ∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂(μₙ m) := by
      rw [lintegral_pos_iff_support hf]
      have hsup : Function.support (fun z : ℝ≥0 =>
          ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ)))) = Set.univ :=
        Set.eq_univ_of_forall (fun z => (hf_pos z).ne')
      rw [hsup]
      simp
    have hle : (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂(μₙ m)) ≤ 1 := by
      calc (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂(μₙ m))
          ≤ ∫⁻ _ : ℝ≥0, (1 : ℝ≥0∞) ∂(μₙ m) := lintegral_mono (fun z => hf_le_one z)
        _ = (μₙ m) Set.univ := lintegral_one
        _ = 1 := measure_univ
    exact ⟨ENNReal.toReal_pos hpos.ne' (ne_top_of_le_ne_top ENNReal.one_ne_top hle),
      by have h := ENNReal.toReal_mono ENNReal.one_ne_top hle; simpa using h⟩
  have hlog : ∀ m, 0 < m →
      Real.log (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂(μₙ m)).toReal
        = Real.log (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂μ).toReal / (m : ℝ) := by
    intro m hm
    have hpowm := hpow m hm
    have hlogm : Real.log (((∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂(μₙ m)).toReal) ^ m)
        = (m : ℝ) * Real.log (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂(μₙ m)).toReal := by
      rw [Real.log_pow]
    rw [hpowm] at hlogm
    have hmne : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    rw [eq_div_iff hmne, mul_comm]
    exact hlogm.symm
  have hsqueeze : ∀ m, 0 < m →
      (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂(μₙ m)).toReal
        * (-Real.log (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂μ).toReal)
        ≤ (m : ℝ) * (1 - (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂(μₙ m)).toReal)
      ∧ (m : ℝ) * (1 - (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂(μₙ m)).toReal)
        ≤ -Real.log (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂μ).toReal := by
    intro m hm
    have hypos := (hy m).1
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hmne : (m : ℝ) ≠ 0 := hmpos.ne'
    have h1 : 1 - (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂(μₙ m)).toReal
        ≤ -Real.log (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂(μₙ m)).toReal := by
      have h := Real.log_le_sub_one_of_pos hypos
      linarith
    have h2 : -Real.log (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂(μₙ m)).toReal
        ≤ (1 - (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂(μₙ m)).toReal)
          / (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂(μₙ m)).toReal := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) <
        ((∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂(μₙ m)).toReal)⁻¹ from by positivity)
      rw [Real.log_inv] at h
      have heq : ((∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂(μₙ m)).toReal)⁻¹ - 1
          = (1 - (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂(μₙ m)).toReal)
            / (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂(μₙ m)).toReal := by
        rw [sub_div, div_self hypos.ne', inv_eq_one_div]
      linarith [h, heq]
    have hvm : -Real.log (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂(μₙ m)).toReal
        = -Real.log (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂μ).toReal / (m : ℝ) := by
      rw [hlog m hm]
      ring
    constructor
    · have h3 : -Real.log (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂μ).toReal / (m : ℝ)
          ≤ (1 - (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂(μₙ m)).toReal)
            / (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂(μₙ m)).toReal := by
        rw [← hvm]; exact h2
      have h4 : (-Real.log (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂μ).toReal / (m : ℝ))
          * (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂(μₙ m)).toReal
          ≤ 1 - (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂(μₙ m)).toReal :=
        (le_div_iff₀ hypos).mp h3
      have h6 : (m : ℝ) * ((-Real.log (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂μ).toReal / (m : ℝ))
          * (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂(μₙ m)).toReal)
          ≤ (m : ℝ) * (1 - (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂(μₙ m)).toReal) :=
        mul_le_mul_of_nonneg_left h4 hmpos.le
      have h7 : (m : ℝ) * ((-Real.log (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂μ).toReal / (m : ℝ))
          * (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂(μₙ m)).toReal)
          = (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂(μₙ m)).toReal
            * (-Real.log (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂μ).toReal) := by
        rw [← mul_assoc, mul_div_cancel₀ _ hmne, mul_comm]
      rw [h7] at h6
      exact h6
    · have h5 : (1 - (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂(μₙ m)).toReal)
          ≤ -Real.log (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂μ).toReal / (m : ℝ) := by
        rw [← hvm]; exact h1
      have h6 := (le_div_iff₀ hmpos).mp h5
      rw [mul_comm]
      exact h6
  have hy1 : Tendsto (fun m => (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂(μₙ m)).toReal)
      atTop (𝓝 1) := by
    have hv0 : Tendsto (fun m : ℕ => -Real.log (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂μ).toReal / (m : ℝ))
        atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    have hlim : Tendsto (fun m : ℕ => 1 - -Real.log (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂μ).toReal / (m : ℝ))
        atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hv0
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
    · filter_upwards [eventually_ge_atTop 1] with m hm
      have h1 := (hsqueeze m hm).2
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hle : 1 - (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂(μₙ m)).toReal
          ≤ -Real.log (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂μ).toReal / (m : ℝ) := by
        have h5 : (1 - (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂(μₙ m)).toReal) * (m : ℝ)
            ≤ -Real.log (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂μ).toReal := by
          rw [mul_comm]; exact h1
        exact (le_div_iff₀ hmpos).mpr h5
      linarith
    · exact Filter.Eventually.of_forall (fun m => (hy m).2)
  have hmain : Tendsto (fun m : ℕ => (m : ℝ) * (1 - (∫⁻ z : ℝ≥0,
        ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂(μₙ m)).toReal))
      atTop (𝓝 (-Real.log (∫⁻ z : ℝ≥0,
        ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂μ).toReal)) := by
    have hlow : Tendsto (fun m => (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂(μₙ m)).toReal
        * (-Real.log (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂μ).toReal))
        atTop (𝓝 (1 * (-Real.log (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂μ).toReal))) :=
      hy1.mul tendsto_const_nhds
    have hlow' : Tendsto (fun m => (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂(μₙ m)).toReal
        * (-Real.log (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂μ).toReal))
        atTop (𝓝 (-Real.log (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂μ).toReal)) := by
      simpa only [one_mul] using hlow
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow' tendsto_const_nhds
    · filter_upwards [eventually_ge_atTop 1] with m hm
      exact (hsqueeze m hm).1
    · filter_upwards [eventually_ge_atTop 1] with m hm
      exact (hsqueeze m hm).2
  have hφtop : Tendsto φ atTop atTop :=
    tendsto_atTop_mono (fun n => StrictMono.id_le hφ n) tendsto_id
  exact hmain.comp hφtop

/-- Pushforward Laplace identity: the Bochner integral of `expNegMass`
against a root pushed forward to `Mass` is the `toReal` of its Laplace transform. -/
lemma map_laplace (μₙ : ℕ → Measure ℝ≥0) (hμ : ∀ n, IsProbabilityMeasure (μₙ n))
    (m : ℕ) (q : Time) :
    (∫ z, (expNegMass q z).toReal ∂((μₙ m).map (fun z : ℝ≥0 => (z : Mass))))
      = (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(q : ℝ) * (z : ℝ))) ∂(μₙ m)).toReal := by
  have hmeas : Measurable (fun z : Mass => (expNegMass q z).toReal) := by
    have h1 : Measurable (fun z : Mass => expNegMass q z) := by
      unfold expNegMass
      exact Measurable.ite (measurableSet_singleton ⊤) measurable_const (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((measurable_const.mul ENNReal.measurable_toReal).neg)))
    exact ENNReal.measurable_toReal.comp h1
  have hpt : ∀ z : ℝ≥0, (expNegMass q (z : Mass)).toReal = Real.exp (-(q : ℝ) * (z : ℝ)) := by
    intro z
    have hne : (z : Mass) ≠ ⊤ := ENNReal.coe_ne_top
    have h2 : expNegMass q (z : Mass) = ENNReal.ofReal (Real.exp (-(q : ℝ) * (z : ℝ))) := by
      unfold expNegMass; rw [if_neg hne, ENNReal.coe_toReal, neg_mul]
    rw [h2, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  have hfm : AEStronglyMeasurable (fun z : ℝ≥0 => Real.exp (-(q : ℝ) * (z : ℝ))) (μₙ m) := by
    apply (Real.measurable_exp.comp ?_).aestronglyMeasurable
    measurability
  calc (∫ z, (expNegMass q z).toReal ∂((μₙ m).map (fun z : ℝ≥0 => (z : Mass))))
      = ∫ z : ℝ≥0, (expNegMass q (z : Mass)).toReal ∂(μₙ m) :=
        MeasureTheory.integral_map ENNReal.continuous_coe.measurable.aemeasurable hmeas.aestronglyMeasurable
    _ = ∫ z : ℝ≥0, Real.exp (-(q : ℝ) * (z : ℝ)) ∂(μₙ m) :=
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ = (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(q : ℝ) * (z : ℝ))) ∂(μₙ m)).toReal :=
        MeasureTheory.integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun z => (Real.exp_pos _).le) hfm

/-- H-R0: the H-04a input packaged from the L1 root data. Measures are the
roots pushed forward to `Mass`, weights are the subsequence indices as finite masses, drifts are zero, `ψ q = log L(q)`. -/
theorem solution
    (μ : Measure ℝ≥0) [IsProbabilityMeasure μ]
    (μₙ : ℕ → Measure ℝ≥0) (hμ : ∀ n, IsProbabilityMeasure (μₙ n))
    (hroot : ∀ n, 0 < n → μ = (μₙ n).iteratedConv n)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ∃ (μ' : ℕ → Measure Mass) (c : ℕ → Mass) (d : ℕ → ℝ) (ψ : Time → ℝ),
      (∀ n, IsFiniteMeasure (μ' n)) ∧
      (∀ n, c n ≠ ⊤) ∧
      ψ = (fun q : Time => Real.log (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(q : ℝ) * (z : ℝ))) ∂μ).toReal) ∧
      (∀ q : Time, Tendsto (fun n => d n * (q : ℝ) +
        (c n).toReal * ((∫ z, (expNegMass q z).toReal ∂μ' n) - 1)) atTop (𝓝 (ψ q))) := by
  refine ⟨fun n => (μₙ (φ n)).map (fun z : ℝ≥0 => (z : Mass)),
    fun n => ((φ n : ℝ≥0) : Mass), fun _ => 0,
    fun q => Real.log (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(q : ℝ) * (z : ℝ))) ∂μ).toReal,
    ?_, ?_, rfl, ?_⟩
  · intro n
    haveI : IsProbabilityMeasure ((μₙ (φ n)).map (fun z : ℝ≥0 => (z : Mass))) := Measure.isProbabilityMeasure_map ENNReal.continuous_coe.measurable.aemeasurable
    infer_instance
  · intro n
    exact ENNReal.coe_ne_top
  · intro q
    have hstep := step0_limit μ μₙ hμ hroot φ hφ q
    have hmain : Tendsto (fun n => (φ n : ℝ) * ((∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(q : ℝ) * (z : ℝ))) ∂(μₙ (φ n))).toReal - 1))
        atTop (𝓝 (Real.log (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(q : ℝ) * (z : ℝ))) ∂μ).toReal)) := by
      have hneg := hstep.neg
      rw [neg_neg] at hneg
      apply hneg.congr
      intro n
      ring
    apply hmain.congr
    intro n
    rw [map_laplace μₙ hμ (φ n) q]
    simp only [ENNReal.coe_toReal, NNReal.coe_natCast]
    ring
