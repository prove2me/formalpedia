-- Prove2me | solution 1 for UniformKIV.theorem_F_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:35:28.180967+00:00
-- url     : https://prove2.me/submissions/1af61250-ff16-4871-8729-1a72697d22aa

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian
import Definitions.hex_cd.hex_87.Def_UniformKIV_Model
import Definitions.hex_cd.hex_48.Def_UniformKIV_Estimator
import Definitions.hex_aa.hex_d2.Def_UniformKIV_Rates
import Definitions.hex_7e.hex_90.Def_UniformKIV_F1Events
import Theorems.hex_a2.hex_5c.Thm_UniformKIV_F1_data_events
import Theorems.hex_9a.hex_f8.Thm_UniformKIV_F1_operator_deviation
import Theorems.hex_25.hex_b1.Thm_UniformKIV_F1_conditional_bound

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory

namespace UniformKIV.F1asm

open UniformKIV

lemma lfun_pos {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) : 0 < lfun η := by
  unfold lfun
  apply Real.log_pos
  rw [lt_div_iff₀ hη0]; linarith

lemma one_le_n {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) (κx κz μ lam η : ℝ) (n : ℕ) (hκz : 0 < κz) (hμ : 0 < μ)
    (hη0 : 0 < η) (hη1 : η < 1)
    (hn : max (Ndeltaz M κz μ η) (3 * Ndelta M κx κz μ lam η) ≤ (n : ℝ)) : 1 ≤ n := by
  have hl := lfun_pos hη0 hη1
  have h1 : 0 < Ndeltaz M κz μ η := by
    unfold Ndeltaz
    have : 0 < max (lfun η * nz M μ) (1 / μ) := lt_max_of_lt_right (by positivity)
    positivity
  have : (0 : ℝ) < n := lt_of_lt_of_le h1 ((le_max_left _ _).trans hn)
  exact_mod_cast this

/-- Lower bound for the product measure of a possibly non-measurable set from a lower bound on
the measurable "good" part of the first coordinate and on the sections. -/
lemma prod_lower {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    [IsProbabilityMeasure μ] (ν : Measure β) [IsProbabilityMeasure ν] (S : Set (α × β))
    (G : Set α) (a b : ℝ) (ha : (μ Gᶜ).toReal ≤ a) (hb0 : 0 ≤ b)
    (hsec : ∀ x ∈ G, (ν {y | (x, y) ∉ S}).toReal ≤ b) :
    1 - a - b ≤ ((μ.prod ν) S).toReal := by
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg.trans ha
  by_cases hb1 : 1 < b
  · exact (by linarith : 1 - a - b ≤ 0).trans ENNReal.toReal_nonneg
  push_neg at hb1
  by_cases ha1 : 1 < a
  · exact (by linarith : 1 - a - b ≤ 0).trans ENNReal.toReal_nonneg
  push_neg at ha1
  set T := toMeasurable (μ.prod ν) S with hT
  have hTm : MeasurableSet T := measurableSet_toMeasurable _ _
  set B := toMeasurable μ Gᶜ with hB
  have hBm : MeasurableSet B := measurableSet_toMeasurable _ _
  have hGB : Bᶜ ⊆ G := by
    intro x hx
    by_contra h
    exact hx (subset_toMeasurable μ Gᶜ h)
  have hμB : μ B = μ Gᶜ := measure_toMeasurable _
  have hprod : (μ.prod ν) S = ∫⁻ x, ν (Prod.mk x ⁻¹' T) ∂μ := by
    rw [← measure_toMeasurable S, Measure.prod_apply hTm]
  -- sections
  have hsecT : ∀ x ∈ Bᶜ, ENNReal.ofReal (1 - b) ≤ ν (Prod.mk x ⁻¹' T) := by
    intro x hx
    have hxG := hGB hx
    have h1 := hsec x hxG
    have hsub : Prod.mk x ⁻¹' S ⊆ Prod.mk x ⁻¹' T :=
      Set.preimage_mono (subset_toMeasurable _ _)
    have hun : (1 : ENNReal) ≤ ν (Prod.mk x ⁻¹' S) + ν {y | (x, y) ∉ S} := by
      calc (1 : ENNReal) = ν Set.univ := measure_univ.symm
        _ = ν (Prod.mk x ⁻¹' S ∪ {y | (x, y) ∉ S}) := by
          congr 1; ext y; simp [em]
        _ ≤ _ := measure_union_le _ _
    have hfin : ν {y | (x, y) ∉ S} ≠ ⊤ := measure_ne_top _ _
    have h2 : ENNReal.ofReal (1 - b) ≤ ν (Prod.mk x ⁻¹' S) := by
      have h3 : ENNReal.ofReal (1 - b) + ν {y | (x, y) ∉ S} ≤ 1 := by
        rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_add (by linarith) ENNReal.toReal_nonneg]
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      have := h3.trans hun
      exact (ENNReal.add_le_add_iff_right hfin).1 this
    exact h2.trans (measure_mono hsub)
  have hlow : ENNReal.ofReal (1 - b) * μ Bᶜ ≤ (μ.prod ν) S := by
    rw [hprod, ← lintegral_indicator_const hBm.compl]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ Bᶜ
    · rw [Set.indicator_of_mem hx]; exact hsecT x hx
    · rw [Set.indicator_of_notMem hx]; exact bot_le
  have hBc : μ Bᶜ = ENNReal.ofReal (1 - (μ Gᶜ).toReal) := by
    rw [prob_compl_eq_one_sub hBm, hμB]
    have hfin : μ Gᶜ ≠ ⊤ := measure_ne_top _ _
    rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one,
      ENNReal.ofReal_toReal hfin]
  have hfinS : (μ.prod ν) S ≠ ⊤ := measure_ne_top _ _
  have := ENNReal.toReal_mono hfinS hlow
  rw [ENNReal.toReal_mul, hBc, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal (by
      have : (μ Gᶜ).toReal ≤ 1 := by rw [← measureReal_def]; exact measureReal_le_one
      linarith)] at this
  refine le_trans ?_ this
  have h0 : 0 ≤ 1 - b := by linarith
  have h1 : 1 - a ≤ 1 - (μ Gᶜ).toReal := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h1 h0]

end UniformKIV.F1asm

open UniformKIV UniformKIV.F1asm in
theorem solution {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) (κx κz σbar : ℝ) (hM : Standing M κx κz σbar)
    (n : ℕ) (μ lam η : ℝ) (hμ : 0 < μ) (hμlam : μ ≤ lam) (hlam1 : lam ≤ 1)
    (hη0 : 0 < η) (hη1 : η < 1)
    (hn : max (Ndeltaz M κz μ η) (3 * Ndelta M κx κz μ lam η) ≤ (n : ℝ))
    (hδB : 3 * deltaOp M κx κz n μ lam η ≤ 1 / 2) (hδz : deltaZ M κz n μ η ≤ 1 / 2) :
    1 - 15 * η ≤ (((sampleLaw M n).prod (multLaw n))
      {p | ‖bootB M n p.1 μ lam p.2 - ZB M n p.1 μ lam p.2‖ ≤
        boundF1 M κx κz σbar n p.1 μ lam η}).toReal := by
  haveI : IsProbabilityMeasure M.P := hM.1
  haveI : IsProbabilityMeasure (sampleLaw M n) := by unfold sampleLaw; infer_instance
  haveI : IsProbabilityMeasure (multLaw n) := by unfold multLaw; infer_instance
  have hn1 : 1 ≤ n := one_le_n M κx κz μ lam η n hM.2.2.2.2.1 hμ hη0 hη1 hn
  have hlam : 0 < lam := lt_of_lt_of_le hμ hμlam
  have hbad := F1_data_events M κx κz σbar hM n hn1 μ η hμ hη0 hη1
  have key := prod_lower (sampleLaw M n) (multLaw n)
    {p | ‖bootB M n p.1 μ lam p.2 - ZB M n p.1 μ lam p.2‖ ≤
        boundF1 M κx κz σbar n p.1 μ lam η}
    {D | F1Good M κx κz σbar n D μ η} (10 * η) (2 * η)
    (by simpa [Set.compl_setOf] using hbad) (by linarith) (by
      intro D hD
      have hop := F1_operator_deviation M κx κz σbar hM n hn1 μ lam η hμ hlam D hD.1
        hD.2.2.1 hD.2.2.2.1
      have := F1_conditional_bound M κx κz σbar hM n hn1 μ lam η hμ hlam hη0 hη1 hδB hδz D hD hop
      simpa [not_le] using this)
  refine le_trans ?_ key
  nlinarith
