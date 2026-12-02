-- Prove2me | solution 1 for Arxiv1706_02824.eq8_temporal_incoherent_limit
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-02T16:31:02.657165+00:00
-- url     : https://prove2.me/submissions/a09376dd-3c4c-4f94-9502-4710f6b861a4

import Mathlib
import Definitions.hex_d6.hex_df.Def_Arxiv1706_02824_Basic
import Theorems.hex_a6.hex_73.Thm_Arxiv1706_02824_sinc_squared_delta_limit

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped ComplexConjugate

open Arxiv1706_02824

private lemma fejerKernelT_nonneg {T : ℝ} (hT : 0 ≤ T) (ν : ℝ) : 0 ≤ fejerKernelT T ν :=
  mul_nonneg hT (sq_nonneg _)

private lemma fejerKernelT_le_self {T : ℝ} (hT : 0 ≤ T) (ν : ℝ) : fejerKernelT T ν ≤ T := by
  unfold fejerKernelT
  have h := Real.abs_sinc_le_one (π * ν * T)
  have h1 : Real.sinc (π * ν * T) ^ 2 ≤ 1 := by
    nlinarith [sq_abs (Real.sinc (π * ν * T)), abs_nonneg (Real.sinc (π * ν * T))]
  nlinarith

private lemma fejerKernelT_le_inv_sq {T : ℝ} (hT : 0 < T) {ν : ℝ} (hν : ν ≠ 0) :
    fejerKernelT T ν ≤ (π ^ 2 * T)⁻¹ * (ν ^ 2)⁻¹ := by
  unfold fejerKernelT
  have hne : π * ν * T ≠ 0 := mul_ne_zero (mul_ne_zero pi_ne_zero hν) hT.ne'
  rw [Real.sinc_of_ne_zero hne, div_pow]
  have hsin : Real.sin (π * ν * T) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have hden_pos : 0 < (π * ν * T) ^ 2 := sq_pos_of_ne_zero hne
  have h1 : T * (Real.sin (π * ν * T) ^ 2 / (π * ν * T) ^ 2) ≤ T * (1 / (π * ν * T) ^ 2) := by
    gcongr
  refine h1.trans (le_of_eq ?_)
  field_simp [pi_ne_zero, hν, hT.ne']

private lemma integrable_fejerKernelT {T : ℝ} (hT : 0 < T) : Integrable (fejerKernelT T) := by
  have hdom : Integrable (fun ν : ℝ => (2 * T + 2 * (π ^ 2 * T)⁻¹) * (1 + ν ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul _
  refine hdom.mono' (by unfold fejerKernelT; fun_prop) (Eventually.of_forall fun ν => ?_)
  rw [Real.norm_of_nonneg (fejerKernelT_nonneg hT.le ν)]
  have hpos : 0 < 1 + ν ^ 2 := by positivity
  by_cases h1 : |ν| ≤ 1
  · have hsq : ν ^ 2 ≤ 1 := by
      have := sq_abs ν; nlinarith [abs_nonneg ν]
    have hle1 : fejerKernelT T ν ≤ T := fejerKernelT_le_self hT.le ν
    have hle2 : T ≤ (2 * T + 2 * (π ^ 2 * T)⁻¹) * (1 + ν ^ 2)⁻¹ := by
      rw [le_mul_inv_iff₀ hpos]
      have hinv : 0 ≤ (π ^ 2 * T)⁻¹ := by positivity
      nlinarith
    exact hle1.trans hle2
  · push Not at h1
    have hν : ν ≠ 0 := by intro h0; simp [h0] at h1; linarith
    have hsq : 1 ≤ ν ^ 2 := by
      have := sq_abs ν; nlinarith [abs_nonneg ν]
    have hle1 := fejerKernelT_le_inv_sq hT hν
    have hle2 : (π ^ 2 * T)⁻¹ * (ν ^ 2)⁻¹ ≤ (2 * T + 2 * (π ^ 2 * T)⁻¹) * (1 + ν ^ 2)⁻¹ := by
      rw [le_mul_inv_iff₀ hpos]
      have hν2 : 0 < ν ^ 2 := sq_pos_of_ne_zero hν
      have hinv : 0 < (π ^ 2 * T)⁻¹ := by positivity
      have hstep : (π ^ 2 * T)⁻¹ * (ν ^ 2)⁻¹ * (1 + ν ^ 2) ≤ (π ^ 2 * T)⁻¹ * (ν ^ 2)⁻¹ * (2 * ν ^ 2) := by
        gcongr; linarith
      have hsimp : (π ^ 2 * T)⁻¹ * (ν ^ 2)⁻¹ * (2 * ν ^ 2) = 2 * (π ^ 2 * T)⁻¹ := by
        field_simp [hν2.ne']
      linarith
    exact hle1.trans hle2

private lemma fejer_tail_bound {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ) :
    ∫ ν in {ν : ℝ | δ ≤ |ν|}, fejerKernelT T ν ≤ 2 / (π ^ 2 * T * δ) := by
  have hset : {ν : ℝ | δ ≤ |ν|} = Set.Iic (-δ) ∪ Set.Ici δ := by
    ext ν; simp [le_abs, le_neg, or_comm]
  have hdisj : Disjoint (Set.Iic (-δ)) (Set.Ici δ) := by
    rw [Set.disjoint_left]
    intro ν h1 h2
    simp only [Set.mem_Iic, Set.mem_Ici] at h1 h2
    linarith
  have hint : Integrable (fejerKernelT T) := integrable_fejerKernelT hT
  rw [hset, setIntegral_union hdisj measurableSet_Ici hint.integrableOn hint.integrableOn]
  have hpos_int : ∫ ν in Set.Ici δ, fejerKernelT T ν ≤ (π ^ 2 * T * δ)⁻¹ := by
    have hrpow : IntegrableOn (fun ν : ℝ => (π ^ 2 * T)⁻¹ * ν ^ (-2 : ℝ)) (Set.Ioi δ) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hδ).const_mul _
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
    have hle : ∫ ν in Set.Ioi δ, fejerKernelT T ν ≤
        ∫ ν in Set.Ioi δ, (π ^ 2 * T)⁻¹ * ν ^ (-2 : ℝ) := by
      refine setIntegral_mono_on hint.integrableOn hrpow measurableSet_Ioi fun ν hν => ?_
      have hνpos : 0 < ν := lt_trans hδ hν
      have hpow : ν ^ (-2 : ℝ) = (ν ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hνpos.le, Real.rpow_natCast]
      rw [hpow]
      exact fejerKernelT_le_inv_sq hT hνpos.ne'
    refine hle.trans (le_of_eq ?_)
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hδ]
    have hpow1 : δ ^ ((-2 : ℝ) + 1) = δ⁻¹ := by
      rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
    rw [hpow1]
    field_simp [pi_ne_zero, hT.ne', hδ.ne']
    ring
  have hneg_int : ∫ ν in Set.Iic (-δ), fejerKernelT T ν = ∫ ν in Set.Ici δ, fejerKernelT T ν := by
    have heven : ∀ ν : ℝ, fejerKernelT T (-ν) = fejerKernelT T ν := by
      intro ν; unfold fejerKernelT
      rw [show π * -ν * T = -(π * ν * T) by ring, Real.sinc_neg]
    have hcomp : ∫ ν in Set.Iic (-δ), fejerKernelT T ν =
        ∫ ν in Set.Ici δ, fejerKernelT T (-ν) := by
      rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ici]
      rw [← MeasureTheory.integral_neg_eq_self]
      congr 1; ext ν
      by_cases h : δ ≤ ν
      · have h' : -ν ≤ -δ := by linarith
        simp [Set.mem_Ici, Set.mem_Iic, h, h']
      · have h' : ¬(-ν ≤ -δ) := by linarith
        simp [Set.mem_Ici, Set.mem_Iic, h, h']
    rw [hcomp]
    simp_rw [heven]
  rw [hneg_int]
  linarith [show 2 * (π ^ 2 * T * δ)⁻¹ = 2 / (π ^ 2 * T * δ) by ring]

private lemma tendsto_fejer_integral_of_bounded_continuousAt
    (g : ℝ → ℂ) (hg_meas : AEStronglyMeasurable g volume)
    (M : ℝ) (hM : ∀ ν, ‖g ν‖ ≤ M) (hg0 : ContinuousAt g 0) :
    Tendsto (fun T : ℝ => ∫ ν : ℝ, (fejerKernelT T ν : ℂ) * g ν) atTop (𝓝 (g 0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hM0 : 0 ≤ M := le_trans (norm_nonneg (g 0)) (hM 0)
  rw [Metric.continuousAt_iff] at hg0
  obtain ⟨δ, hδ, hδ_bound⟩ := hg0 (ε / 2) (half_pos hε)
  let C : ℝ := 4 * (M + 1) / (π ^ 2 * δ)
  refine ⟨max 1 (2 * C / ε + 1), fun T hT => ?_⟩
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hT)
  have hTbig : 2 * C / ε + 1 ≤ T := le_trans (le_max_right _ _) hT
  have hf_int : Integrable (fejerKernelT T) := integrable_fejerKernelT hTpos
  have hf_one : ∫ ν : ℝ, fejerKernelT T ν = 1 := sinc_squared_delta_limit.2.2.1 T hTpos
  have hfg_int : Integrable (fun ν : ℝ => (fejerKernelT T ν : ℂ) * g ν) := by
    refine (hf_int.mul_const M).mono' ?_ (Eventually.of_forall fun ν => ?_)
    · exact (Complex.continuous_ofReal.comp (by unfold fejerKernelT; fun_prop)).aestronglyMeasurable.mul hg_meas
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (fejerKernelT_nonneg hTpos.le ν)]
      exact mul_le_mul_of_nonneg_left (hM ν) (fejerKernelT_nonneg hTpos.le ν)
  have hfc_int : Integrable (fun ν : ℝ => (fejerKernelT T ν : ℂ) * g 0) :=
    (Complex.ofRealCLM.integrable_comp hf_int).mul_const (g 0)
  have hsub : (∫ ν : ℝ, (fejerKernelT T ν : ℂ) * g ν) - g 0 =
      ∫ ν : ℝ, (fejerKernelT T ν : ℂ) * (g ν - g 0) := by
    have h1 : g 0 = ∫ ν : ℝ, (fejerKernelT T ν : ℂ) * g 0 := by
      rw [integral_mul_const, integral_complex_ofReal, hf_one, Complex.ofReal_one, one_mul]
    conv_lhs => rw [h1]
    rw [← integral_sub hfg_int hfc_int]
    congr 1; ext ν; ring
  rw [dist_eq_norm, hsub]
  have hnorm_le : ‖∫ ν : ℝ, (fejerKernelT T ν : ℂ) * (g ν - g 0)‖ ≤
      ∫ ν : ℝ, fejerKernelT T ν * ‖g ν - g 0‖ := by
    calc ‖∫ ν : ℝ, (fejerKernelT T ν : ℂ) * (g ν - g 0)‖
        ≤ ∫ ν : ℝ, ‖(fejerKernelT T ν : ℂ) * (g ν - g 0)‖ := norm_integral_le_integral_norm _
      _ = ∫ ν : ℝ, fejerKernelT T ν * ‖g ν - g 0‖ := by
          congr 1; ext ν
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (fejerKernelT_nonneg hTpos.le ν)]
  have hprod_int : Integrable (fun ν : ℝ => fejerKernelT T ν * ‖g ν - g 0‖) := by
    refine (hf_int.mul_const (2 * M)).mono' ?_ (Eventually.of_forall fun ν => ?_)
    · exact (by unfold fejerKernelT; fun_prop : Continuous (fejerKernelT T)).aestronglyMeasurable.mul
        (hg_meas.sub aestronglyMeasurable_const).norm
    · rw [Real.norm_of_nonneg (mul_nonneg (fejerKernelT_nonneg hTpos.le ν) (norm_nonneg _))]
      refine mul_le_mul_of_nonneg_left ?_ (fejerKernelT_nonneg hTpos.le ν)
      calc ‖g ν - g 0‖ ≤ ‖g ν‖ + ‖g 0‖ := norm_sub_le _ _
        _ ≤ M + M := add_le_add (hM ν) (hM 0)
        _ = 2 * M := by ring
  let S : Set ℝ := {ν : ℝ | δ ≤ |ν|}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_const continuous_abs.measurable
  have hsplit : ∫ ν : ℝ, fejerKernelT T ν * ‖g ν - g 0‖ =
      (∫ ν in Sᶜ, fejerKernelT T ν * ‖g ν - g 0‖) +
      (∫ ν in S, fejerKernelT T ν * ‖g ν - g 0‖) := by
    rw [add_comm, integral_add_compl hS_meas hprod_int]
  have hinner : ∫ ν in Sᶜ, fejerKernelT T ν * ‖g ν - g 0‖ ≤ ε / 2 := by
    have h1 : ∫ ν in Sᶜ, fejerKernelT T ν * ‖g ν - g 0‖ ≤
        ∫ ν in Sᶜ, fejerKernelT T ν * (ε / 2) := by
      refine setIntegral_mono_on hprod_int.integrableOn (hf_int.mul_const _).integrableOn
        hS_meas.compl fun ν hν => ?_
      have hlt : |ν| < δ := by simpa [S] using hν
      have hdist : ‖g ν - g 0‖ < ε / 2 := by
        simpa [Real.dist_eq, dist_eq_norm] using hδ_bound (by simpa [Real.dist_eq] using hlt)
      exact mul_le_mul_of_nonneg_left hdist.le (fejerKernelT_nonneg hTpos.le ν)
    have h2 : ∫ ν in Sᶜ, fejerKernelT T ν * (ε / 2) ≤ ∫ ν : ℝ, fejerKernelT T ν * (ε / 2) := by
      refine setIntegral_le_integral (hf_int.mul_const _) (Eventually.of_forall fun ν => ?_)
      exact mul_nonneg (fejerKernelT_nonneg hTpos.le ν) (half_pos hε).le
    have h3 : ∫ ν : ℝ, fejerKernelT T ν * (ε / 2) = ε / 2 := by
      rw [integral_mul_const, hf_one, one_mul]
    linarith
  have houter : ∫ ν in S, fejerKernelT T ν * ‖g ν - g 0‖ < ε / 2 := by
    have h1 : ∫ ν in S, fejerKernelT T ν * ‖g ν - g 0‖ ≤
        ∫ ν in S, fejerKernelT T ν * (2 * (M + 1)) := by
      refine setIntegral_mono_on hprod_int.integrableOn (hf_int.mul_const _).integrableOn
        hS_meas fun ν _ => ?_
      have hb : ‖g ν - g 0‖ ≤ 2 * (M + 1) := by
        calc ‖g ν - g 0‖ ≤ ‖g ν‖ + ‖g 0‖ := norm_sub_le _ _
          _ ≤ M + M := add_le_add (hM ν) (hM 0)
          _ ≤ 2 * (M + 1) := by linarith
      exact mul_le_mul_of_nonneg_left hb (fejerKernelT_nonneg hTpos.le ν)
    rw [integral_mul_const] at h1
    have htail := fejer_tail_bound hTpos hδ
    have h2 : (∫ ν in S, fejerKernelT T ν) * (2 * (M + 1)) ≤
        (2 / (π ^ 2 * T * δ)) * (2 * (M + 1)) := by
      gcongr
    have h3 : (2 / (π ^ 2 * T * δ)) * (2 * (M + 1)) = C / T := by
      dsimp only [C]; field_simp [pi_ne_zero, hTpos.ne', hδ.ne']; ring
    have hCpos : 0 < C := by dsimp only [C]; positivity
    have h4 : C / T < ε / 2 := by
      rw [div_lt_div_iff₀ hTpos zero_lt_two]
      have h5 : 2 * C / ε < T := by linarith
      have h6 : 2 * C < T * ε := (div_lt_iff₀ hε).mp h5
      linarith
    linarith
  linarith

private lemma cauchy_schwarz_real {f g : ℝ → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    (∫ x, |f x| * |g x|) ^ 2 ≤ (∫ x, f x ^ 2) * (∫ x, g x ^ 2) := by
  have hf2 : Integrable (fun x => f x ^ 2) volume := hf.integrable_sq
  have hg2 : Integrable (fun x => g x ^ 2) volume := hg.integrable_sq
  have hfg : Integrable (fun x => |f x| * |g x|) volume := hf.norm.integrable_mul hg.norm
  have hI1 : 0 ≤ ∫ x, f x ^ 2 := integral_nonneg fun x => sq_nonneg _
  have hI2 : 0 ≤ ∫ x, g x ^ 2 := integral_nonneg fun x => sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (∫ x, f x ^ 2) - 2 * t * (∫ x, |f x| * |g x|) + (∫ x, g x ^ 2) := by
    intro t
    have h0 : 0 ≤ ∫ x, (t * |f x| - |g x|) ^ 2 := integral_nonneg fun x => sq_nonneg _
    have hrew : (fun x => (t * |f x| - |g x|) ^ 2) =
        fun x => (t ^ 2 * f x ^ 2 - 2 * t * (|f x| * |g x|)) + g x ^ 2 := by
      ext x; nlinarith [sq_abs (f x), sq_abs (g x)]
    have hi1 : Integrable (fun x => t ^ 2 * f x ^ 2 - 2 * t * (|f x| * |g x|)) volume :=
      (hf2.const_mul (t ^ 2)).sub (hfg.const_mul (2 * t))
    rw [hrew, integral_add hi1 hg2, integral_sub (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at h0
    exact h0
  rcases eq_or_lt_of_le hI1 with h0 | hpos
  · have hzero : ∫ x, |f x| * |g x| = 0 := by
      by_contra hne
      have hspec := hquad ((∫ x, g x ^ 2) / (2 * (∫ x, |f x| * |g x|)) + 1)
      rw [← h0, mul_zero, zero_sub] at hspec
      have hnn : 0 < ∫ x, |f x| * |g x| :=
        lt_of_le_of_ne (integral_nonneg fun x => mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Ne.symm hne)
      have heq : -(2 * ((∫ x, g x ^ 2) / (2 * (∫ x, |f x| * |g x|)) + 1) * (∫ x, |f x| * |g x|)) +
          (∫ x, g x ^ 2) = -2 * (∫ x, |f x| * |g x|) := by
        field_simp [hnn.ne']; ring
      linarith
    rw [hzero, ← h0]; simp
  · have hspec := hquad ((∫ x, |f x| * |g x|) / (∫ x, f x ^ 2))
    have hmul := mul_nonneg hpos.le hspec
    have heq : (∫ x, f x ^ 2) *
        (((∫ x, |f x| * |g x|) / (∫ x, f x ^ 2)) ^ 2 * (∫ x, f x ^ 2) -
          2 * ((∫ x, |f x| * |g x|) / (∫ x, f x ^ 2)) * (∫ x, |f x| * |g x|) + (∫ x, g x ^ 2)) =
        (∫ x, f x ^ 2) * (∫ x, g x ^ 2) - (∫ x, |f x| * |g x|) ^ 2 := by
      field_simp [hpos.ne']; ring
    linarith

private lemma autocorr_complex_continuous {W : ℝ → ℂ} (hW2 : MemLp W 2 volume) :
    Continuous (fun h : ℝ => ∫ ν : ℝ, W ν * conj (W (ν - h))) := by
  let g : ℝ → ℂ := fun h => ∫ ν : ℝ, W ν * conj (W (ν - h))
  have hmem_sub : ∀ (f : ℝ → ℂ) (h : ℝ), MemLp f 2 volume → MemLp (fun ν => f (ν - h)) 2 volume := by
    intro f h hf
    exact hf.comp_measurePreserving (measurePreserving_sub_right volume h)
  have hmem_conj : ∀ (f : ℝ → ℂ), MemLp f 2 volume → MemLp (fun ν => conj (f ν)) 2 volume := by
    intro f hf
    exact hf.mono (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable)
      (Eventually.of_forall fun ν => by simp)
  have hdiff_bound : ∀ (f φ : ℝ → ℂ) (hf : MemLp f 2 volume) (hφ : MemLp φ 2 volume) (h : ℝ),
      ‖(∫ ν, f ν * conj (f (ν - h))) - (∫ ν, φ ν * conj (φ (ν - h)))‖ ≤
        (Real.sqrt (∫ ν, ‖f ν‖ ^ 2) + Real.sqrt (∫ ν, ‖φ ν‖ ^ 2)) *
          Real.sqrt (∫ ν, ‖f ν - φ ν‖ ^ 2) := by
    intro f φ hf hφ h
    have hi1 : Integrable (fun ν => f ν * conj (f (ν - h))) volume :=
      hf.integrable_mul (hmem_conj _ (hmem_sub f h hf))
    have hi2 : Integrable (fun ν => φ ν * conj (φ (ν - h))) volume :=
      hφ.integrable_mul (hmem_conj _ (hmem_sub φ h hφ))
    rw [← integral_sub hi1 hi2]
    have hsplit : ∀ ν : ℝ, ‖f ν * conj (f (ν - h)) - φ ν * conj (φ (ν - h))‖ ≤
        ‖f ν - φ ν‖ * ‖f (ν - h)‖ + ‖φ ν‖ * ‖f (ν - h) - φ (ν - h)‖ := by
      intro ν
      have heq : f ν * conj (f (ν - h)) - φ ν * conj (φ (ν - h)) =
          (f ν - φ ν) * conj (f (ν - h)) + φ ν * conj (f (ν - h) - φ (ν - h)) := by
        simp [map_sub]; ring
      rw [heq]
      calc ‖(f ν - φ ν) * conj (f (ν - h)) + φ ν * conj (f (ν - h) - φ (ν - h))‖
          ≤ ‖(f ν - φ ν) * conj (f (ν - h))‖ + ‖φ ν * conj (f (ν - h) - φ (ν - h))‖ := norm_add_le _ _
        _ = ‖f ν - φ ν‖ * ‖f (ν - h)‖ + ‖φ ν‖ * ‖f (ν - h) - φ (ν - h)‖ := by
            rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
    have ht1 : Integrable (fun ν => ‖f ν - φ ν‖ * ‖f (ν - h)‖) volume :=
      (hf.sub hφ).norm.integrable_mul (hmem_sub f h hf).norm
    have ht2 : Integrable (fun ν => ‖φ ν‖ * ‖f (ν - h) - φ (ν - h)‖) volume :=
      hφ.norm.integrable_mul (hmem_sub (fun ν => f ν - φ ν) h (hf.sub hφ)).norm
    have hstep1 : ‖∫ ν, (f ν * conj (f (ν - h)) - φ ν * conj (φ (ν - h)))‖ ≤
        (∫ ν, ‖f ν - φ ν‖ * ‖f (ν - h)‖) + (∫ ν, ‖φ ν‖ * ‖f (ν - h) - φ (ν - h)‖) := by
      calc ‖∫ ν, (f ν * conj (f (ν - h)) - φ ν * conj (φ (ν - h)))‖
          ≤ ∫ ν, ‖f ν * conj (f (ν - h)) - φ ν * conj (φ (ν - h))‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ ν, (‖f ν - φ ν‖ * ‖f (ν - h)‖ + ‖φ ν‖ * ‖f (ν - h) - φ (ν - h)‖) :=
            integral_mono (hi1.sub hi2).norm (ht1.add ht2) hsplit
        _ = _ := integral_add ht1 ht2
    have hcs1 : ∫ ν, ‖f ν - φ ν‖ * ‖f (ν - h)‖ ≤
        Real.sqrt (∫ ν, ‖f ν - φ ν‖ ^ 2) * Real.sqrt (∫ ν, ‖f ν‖ ^ 2) := by
      have hcs := cauchy_schwarz_real (hf.sub hφ).norm (hmem_sub f h hf).norm
      simp only [abs_norm] at hcs
      rw [integral_sub_right_eq_self (fun ν => ‖f ν‖ ^ 2) h] at hcs
      have hsqrt := Real.sqrt_le_sqrt hcs
      rw [Real.sqrt_sq (integral_nonneg fun ν => mul_nonneg (norm_nonneg _) (norm_nonneg _)),
        Real.sqrt_mul (integral_nonneg fun ν => sq_nonneg _)] at hsqrt
      exact hsqrt
    have hcs2 : ∫ ν, ‖φ ν‖ * ‖f (ν - h) - φ (ν - h)‖ ≤
        Real.sqrt (∫ ν, ‖φ ν‖ ^ 2) * Real.sqrt (∫ ν, ‖f ν - φ ν‖ ^ 2) := by
      have hcs := cauchy_schwarz_real hφ.norm (hmem_sub (fun ν => f ν - φ ν) h (hf.sub hφ)).norm
      simp only [abs_norm] at hcs
      rw [integral_sub_right_eq_self (fun ν => ‖f ν - φ ν‖ ^ 2) h] at hcs
      have hsqrt := Real.sqrt_le_sqrt hcs
      rw [Real.sqrt_sq (integral_nonneg fun ν => mul_nonneg (norm_nonneg _) (norm_nonneg _)),
        Real.sqrt_mul (integral_nonneg fun ν => sq_nonneg _)] at hsqrt
      exact hsqrt
    linarith
  rw [Metric.continuous_iff]
  intro h0 ε hε
  let B : ℝ := Real.sqrt (∫ ν, ‖W ν‖ ^ 2) + 1
  have hBpos : 0 < B := by positivity
  let η : ℝ := min 1 (ε / (6 * B))
  have hηpos : 0 < η := lt_min zero_lt_one (div_pos hε (by positivity))
  have hW2' : MemLp W (ENNReal.ofReal 2) volume := by simpa using hW2
  obtain ⟨φ, hφ_supp, hφ_err, hφ_cont, hφ_mem'⟩ :=
    hW2'.exists_hasCompactSupport_integral_rpow_sub_le (by norm_num : (0 : ℝ) < 2) (sq_pos_of_pos hηpos)
  have hφ_mem : MemLp φ 2 volume := by simpa using hφ_mem'
  have hφ_err2 : ∫ ν, ‖W ν - φ ν‖ ^ 2 ≤ η ^ 2 := by
    simpa [Real.rpow_two] using hφ_err
  have hsqrt_err : Real.sqrt (∫ ν, ‖W ν - φ ν‖ ^ 2) ≤ η := by
    calc Real.sqrt (∫ ν, ‖W ν - φ ν‖ ^ 2) ≤ Real.sqrt (η ^ 2) := Real.sqrt_le_sqrt hφ_err2
      _ = η := Real.sqrt_sq hηpos.le
  have hφ_norm : Real.sqrt (∫ ν, ‖φ ν‖ ^ 2) ≤ Real.sqrt (∫ ν, ‖W ν‖ ^ 2) + η := by
    have htri : ∫ ν, ‖φ ν‖ ^ 2 ≤
        (Real.sqrt (∫ ν, ‖W ν‖ ^ 2) + Real.sqrt (∫ ν, ‖W ν - φ ν‖ ^ 2)) ^ 2 := by
      have hle : ∀ ν, ‖φ ν‖ ^ 2 ≤ ‖W ν‖ ^ 2 + 2 * (‖W ν‖ * ‖W ν - φ ν‖) + ‖W ν - φ ν‖ ^ 2 := by
        intro ν
        have h1 : ‖φ ν‖ ≤ ‖W ν‖ + ‖W ν - φ ν‖ := by
          calc ‖φ ν‖ = ‖W ν - (W ν - φ ν)‖ := by ring_nf
            _ ≤ ‖W ν‖ + ‖W ν - φ ν‖ := norm_sub_le _ _
        nlinarith [norm_nonneg (φ ν), norm_nonneg (W ν), norm_nonneg (W ν - φ ν)]
      have hi_mid : Integrable (fun ν => ‖W ν‖ * ‖W ν - φ ν‖) volume :=
        hW2.norm.integrable_mul (hW2.sub hφ_mem).norm
      have hi_left : Integrable (fun ν => ‖W ν‖ ^ 2 + 2 * (‖W ν‖ * ‖W ν - φ ν‖)) volume :=
        hW2.norm.integrable_sq.add (hi_mid.const_mul 2)
      have hi_err : Integrable (fun ν => ‖W ν - φ ν‖ ^ 2) volume :=
        (hW2.sub hφ_mem).norm.integrable_sq
      have hi_rhs : Integrable (fun ν => (‖W ν‖ ^ 2 + 2 * (‖W ν‖ * ‖W ν - φ ν‖)) + ‖W ν - φ ν‖ ^ 2) volume :=
        hi_left.add hi_err
      have hint_le : ∫ ν, ‖φ ν‖ ^ 2 ≤
          (∫ ν, ‖W ν‖ ^ 2) + 2 * (∫ ν, ‖W ν‖ * ‖W ν - φ ν‖) + (∫ ν, ‖W ν - φ ν‖ ^ 2) := by
        calc ∫ ν, ‖φ ν‖ ^ 2
            ≤ ∫ ν, ((‖W ν‖ ^ 2 + 2 * (‖W ν‖ * ‖W ν - φ ν‖)) + ‖W ν - φ ν‖ ^ 2) :=
              integral_mono hφ_mem.norm.integrable_sq hi_rhs hle
          _ = _ := by
              rw [integral_add hi_left hi_err,
                integral_add hW2.norm.integrable_sq (hi_mid.const_mul 2), integral_const_mul]
      have hcs := cauchy_schwarz_real hW2.norm (hW2.sub hφ_mem).norm
      simp only [abs_norm] at hcs
      have hcs_sqrt : ∫ ν, ‖W ν‖ * ‖W ν - φ ν‖ ≤
          Real.sqrt (∫ ν, ‖W ν‖ ^ 2) * Real.sqrt (∫ ν, ‖W ν - φ ν‖ ^ 2) := by
        have h := Real.sqrt_le_sqrt hcs
        rw [Real.sqrt_sq (integral_nonneg fun ν => mul_nonneg (norm_nonneg _) (norm_nonneg _)),
          Real.sqrt_mul (integral_nonneg fun ν => sq_nonneg _)] at h
        exact h
      have hsq1 : Real.sqrt (∫ ν, ‖W ν‖ ^ 2) ^ 2 = ∫ ν, ‖W ν‖ ^ 2 :=
        Real.sq_sqrt (integral_nonneg fun ν => sq_nonneg _)
      have hsq2 : Real.sqrt (∫ ν, ‖W ν - φ ν‖ ^ 2) ^ 2 = ∫ ν, ‖W ν - φ ν‖ ^ 2 :=
        Real.sq_sqrt (integral_nonneg fun ν => sq_nonneg _)
      nlinarith
    have hsqrt := Real.sqrt_le_sqrt htri
    rw [Real.sqrt_sq (by positivity)] at hsqrt
    linarith
  have hunif : ∀ h : ℝ, ‖g h - ∫ ν, φ ν * conj (φ (ν - h))‖ ≤ ε / 3 := by
    intro h
    have hb := hdiff_bound W φ hW2 hφ_mem h
    have hη1 : η ≤ 1 := min_le_left _ _
    have hsum : Real.sqrt (∫ ν, ‖W ν‖ ^ 2) + Real.sqrt (∫ ν, ‖φ ν‖ ^ 2) ≤ 2 * B := by
      dsimp only [B]; linarith
    have hprod : (Real.sqrt (∫ ν, ‖W ν‖ ^ 2) + Real.sqrt (∫ ν, ‖φ ν‖ ^ 2)) *
        Real.sqrt (∫ ν, ‖W ν - φ ν‖ ^ 2) ≤ 2 * B * η := by
      refine mul_le_mul hsum hsqrt_err (Real.sqrt_nonneg _) (by positivity)
    have hη2 : η ≤ ε / (6 * B) := min_le_right _ _
    have hfinal : 2 * B * η ≤ ε / 3 := by
      have h1 : 2 * B * η ≤ 2 * B * (ε / (6 * B)) := by gcongr
      have h2 : 2 * B * (ε / (6 * B)) = ε / 3 := by field_simp [hBpos.ne']; ring
      linarith
    exact hb.trans (hprod.trans hfinal)
  have hgφ_cont : Continuous (fun h : ℝ => ∫ ν, φ ν * conj (φ (ν - h))) := by
    obtain ⟨M, hM⟩ := hφ_cont.bounded_above_of_compact_support hφ_supp
    have hφ_int : Integrable φ volume := hφ_cont.integrable_of_hasCompactSupport hφ_supp
    refine continuous_of_dominated (bound := fun ν => ‖φ ν‖ * M) ?_ ?_ (hφ_int.norm.mul_const M) ?_
    · intro h
      exact (hφ_cont.mul (Complex.continuous_conj.comp (hφ_cont.comp (continuous_id.sub continuous_const)))).aestronglyMeasurable
    · intro h
      refine Eventually.of_forall fun ν => ?_
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left (hM (ν - h)) (norm_nonneg _)
    · refine Eventually.of_forall fun ν => ?_
      exact continuous_const.mul (Complex.continuous_conj.comp (hφ_cont.comp (continuous_const.sub continuous_id)))
  rw [Metric.continuous_iff] at hgφ_cont
  obtain ⟨δ, hδ, hδ_bound⟩ := hgφ_cont h0 (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun h hh => ?_⟩
  rw [dist_eq_norm]
  have h1 := hunif h
  have h2 := hunif h0
  have h3 : ‖(∫ ν, φ ν * conj (φ (ν - h))) - (∫ ν, φ ν * conj (φ (ν - h0)))‖ < ε / 3 := by
    simpa [dist_eq_norm] using hδ_bound h hh
  have htri : ‖g h - g h0‖ ≤
      ‖g h - ∫ ν, φ ν * conj (φ (ν - h))‖ +
      ‖(∫ ν, φ ν * conj (φ (ν - h))) - (∫ ν, φ ν * conj (φ (ν - h0)))‖ +
      ‖g h0 - ∫ ν, φ ν * conj (φ (ν - h0))‖ := by
    calc ‖g h - g h0‖
        = ‖(g h - ∫ ν, φ ν * conj (φ (ν - h))) +
            ((∫ ν, φ ν * conj (φ (ν - h))) - (∫ ν, φ ν * conj (φ (ν - h0)))) -
            (g h0 - ∫ ν, φ ν * conj (φ (ν - h0)))‖ := by congr 1; abel
      _ ≤ ‖(g h - ∫ ν, φ ν * conj (φ (ν - h))) +
            ((∫ ν, φ ν * conj (φ (ν - h))) - (∫ ν, φ ν * conj (φ (ν - h0))))‖ +
            ‖g h0 - ∫ ν, φ ν * conj (φ (ν - h0))‖ := norm_sub_le _ _
      _ ≤ _ := by gcongr; exact norm_add_le _ _
  linarith

private lemma mul_sincSqIntegral_eq_fejer (W : ℝ → ℂ) (hW : Integrable W) {T : ℝ} (hT : 0 < T) :
    (T : ℂ) * sincSqIntegral W T =
      ∫ h : ℝ, (fejerKernelT T h : ℂ) * ∫ ν : ℝ, W ν * conj (W (ν - h)) := by
  unfold sincSqIntegral
  rw [← integral_const_mul]
  have hinner : ∀ ν1 : ℝ,
      (T : ℂ) * (∫ ν2, W ν1 * conj (W ν2) * ((Real.sinc (π * (ν1 - ν2) * T) ^ 2 : ℝ) : ℂ)) =
        ∫ h : ℝ, (fejerKernelT T h : ℂ) * (W ν1 * conj (W (ν1 - h))) := by
    intro ν1
    rw [← integral_const_mul]
    have hrew : (fun ν2 : ℝ => (T : ℂ) * (W ν1 * conj (W ν2) * ((Real.sinc (π * (ν1 - ν2) * T) ^ 2 : ℝ) : ℂ))) =
        fun ν2 : ℝ => (fejerKernelT T (ν1 - ν2) : ℂ) * (W ν1 * conj (W ν2)) := by
      ext ν2; unfold fejerKernelT; push_cast; ring
    rw [hrew]
    simpa [sub_sub_cancel] using
      (MeasureTheory.integral_sub_left_eq_self
        (fun u : ℝ => (fejerKernelT T (ν1 - u) : ℂ) * (W ν1 * conj (W u))) volume ν1).symm
  simp_rw [hinner]
  have hswap_int : Integrable (fun p : ℝ × ℝ => (fejerKernelT T p.2 : ℂ) * (W p.1 * conj (W (p.1 - p.2))))
      (volume.prod volume) := by
    let e : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
      { toFun := fun p => (p.1, p.1 - p.2)
        invFun := fun p => (p.1, p.1 - p.2)
        left_inv := fun p => by simp
        right_inv := fun p => by simp
        measurable_toFun := measurable_fst.prodMk (measurable_fst.sub measurable_snd)
        measurable_invFun := measurable_fst.prodMk (measurable_fst.sub measurable_snd) }
    have hmp : MeasurePreserving e (volume.prod volume) (volume.prod volume) := by
      refine ⟨e.measurable, ?_⟩
      refine Measure.ext fun s hs => ?_
      rw [Measure.map_apply e.measurable hs, Measure.prod_apply (hs.preimage e.measurable),
        Measure.prod_apply hs]
      congr 1; ext x
      have hpre : Prod.mk x ⁻¹' (e ⁻¹' s) = (fun y : ℝ => x + (-y)) ⁻¹' (Prod.mk x ⁻¹' s) := by
        ext y; simp [e, sub_eq_add_neg]
      rw [hpre]
      have hmp_x : MeasurePreserving (fun y : ℝ => x + (-y)) volume volume :=
        (measurePreserving_add_left volume x).comp (Measure.measurePreserving_neg volume)
      exact hmp_x.measure_preimage (hs.preimage measurable_prodMk_left).nullMeasurableSet
    have hdom' : Integrable (fun p : ℝ × ℝ => T * (‖W p.1‖ * ‖W (p.1 - p.2)‖)) (volume.prod volume) := by
      have h1 : Integrable (fun p : ℝ × ℝ => T * (‖W p.1‖ * ‖W p.2‖)) (volume.prod volume) :=
        (hW.norm.mul_prod hW.norm).const_mul T
      exact (hmp.integrable_comp_emb e.measurableEmbedding).mpr h1
    have hmeas : AEStronglyMeasurable
        (fun p : ℝ × ℝ => (fejerKernelT T p.2 : ℂ) * (W p.1 * conj (W (p.1 - p.2))))
        (volume.prod volume) := by
      have hf1 : AEStronglyMeasurable (fun p : ℝ × ℝ => (fejerKernelT T p.2 : ℂ)) (volume.prod volume) :=
        (Complex.continuous_ofReal.comp ((by unfold fejerKernelT; fun_prop : Continuous (fejerKernelT T)).comp continuous_snd)).aestronglyMeasurable
      have hf2 : AEStronglyMeasurable (fun p : ℝ × ℝ => W p.1) (volume.prod volume) :=
        hW.aestronglyMeasurable.comp_fst
      have hf3 : AEStronglyMeasurable (fun p : ℝ × ℝ => conj (W (p.1 - p.2))) (volume.prod volume) :=
        (Complex.continuous_conj.comp_aestronglyMeasurable hW.aestronglyMeasurable).comp_snd.comp_measurePreserving hmp
      exact hf1.mul (hf2.mul hf3)
    refine hdom'.mono' hmeas (Eventually.of_forall fun p => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_conj,
      Real.norm_of_nonneg (fejerKernelT_nonneg hT.le p.2)]
    exact mul_le_mul_of_nonneg_right (fejerKernelT_le_self hT.le p.2) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [integral_integral_swap hswap_int]
  congr 1; ext h
  rw [integral_const_mul]

theorem solution (W : ℝ → ℂ) (hW : Integrable W) (hW2 : MemLp W 2) :
    Tendsto (fun T : ℝ => (T : ℂ) * sincSqIntegral W T) atTop
      (𝓝 ((∫ ν : ℝ, ‖W ν‖ ^ 2 : ℝ) : ℂ)) ∧
    Tendsto (fun T : ℝ => sincSqIntegral W T) atTop (𝓝 0) ∧
    ∀ (J : ℂ) (s : ℝ → ℝ), (∀ ν, 0 ≤ s ν) → Integrable s → MemLp s 2 → ∫ ν : ℝ, s ν = 1 →
      (∀ ν, W ν = J * (s ν : ℂ)) →
      Tendsto (fun T : ℝ => (T : ℂ) * sincSqIntegral W T) atTop
        (𝓝 ((coherenceTime s * ‖J‖ ^ 2 : ℝ) : ℂ)) := by
  let g : ℝ → ℂ := fun h => ∫ ν : ℝ, W ν * conj (W (ν - h))
  have hg_cont : Continuous g := autocorr_complex_continuous hW2
  have hg_bound : ∀ h : ℝ, ‖g h‖ ≤ ∫ ν : ℝ, ‖W ν‖ ^ 2 := by
    intro h
    have hsub : MemLp (fun ν => W (ν - h)) 2 volume :=
      hW2.comp_measurePreserving (measurePreserving_sub_right volume h)
    have hprod : Integrable (fun ν => W ν * conj (W (ν - h))) volume :=
      hW2.integrable_mul (hsub.mono (Complex.continuous_conj.comp_aestronglyMeasurable hsub.aestronglyMeasurable)
        (Eventually.of_forall fun ν => by simp))
    have hdom : Integrable (fun ν => (‖W ν‖ ^ 2 + ‖W (ν - h)‖ ^ 2) / 2) volume :=
      (hW2.norm.integrable_sq.add hsub.norm.integrable_sq).div_const 2
    calc ‖∫ ν, W ν * conj (W (ν - h))‖
        ≤ ∫ ν, ‖W ν * conj (W (ν - h))‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ ν, (‖W ν‖ ^ 2 + ‖W (ν - h)‖ ^ 2) / 2 := by
          refine integral_mono hprod.norm hdom fun ν => ?_
          rw [norm_mul, Complex.norm_conj]
          nlinarith [sq_nonneg (‖W ν‖ - ‖W (ν - h)‖)]
      _ = ((∫ ν, ‖W ν‖ ^ 2) + (∫ ν, ‖W (ν - h)‖ ^ 2)) / 2 := by
          rw [integral_div, integral_add hW2.norm.integrable_sq hsub.norm.integrable_sq]
      _ = ∫ ν, ‖W ν‖ ^ 2 := by
          rw [integral_sub_right_eq_self (fun ν => ‖W ν‖ ^ 2) h]; ring
  have hg0 : g 0 = ((∫ ν : ℝ, ‖W ν‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [g]
    have hrew : (fun ν : ℝ => W ν * conj (W (ν - 0))) = fun ν : ℝ => ((‖W ν‖ ^ 2 : ℝ) : ℂ) := by
      ext ν; simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hrew, integral_complex_ofReal]
  have hlim1 : Tendsto (fun T : ℝ => (T : ℂ) * sincSqIntegral W T) atTop
      (𝓝 ((∫ ν : ℝ, ‖W ν‖ ^ 2 : ℝ) : ℂ)) := by
    have hf := tendsto_fejer_integral_of_bounded_continuousAt g hg_cont.aestronglyMeasurable
      (∫ ν : ℝ, ‖W ν‖ ^ 2) hg_bound hg_cont.continuousAt
    rw [hg0] at hf
    refine hf.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact (mul_sincSqIntegral_eq_fejer W hW hT).symm
  refine ⟨hlim1, ?_, ?_⟩
  · have hinv : Tendsto (fun T : ℝ => ((T : ℂ))⁻¹) atTop (𝓝 0) :=
      (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero |>.congr fun T => by simp
    have hprod := hinv.mul hlim1
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hTne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
    field_simp [hTne]
  · intro J s hs _ _ _ hW_eq
    have heq : (∫ ν : ℝ, ‖W ν‖ ^ 2) = coherenceTime s * ‖J‖ ^ 2 := by
      unfold coherenceTime
      have hrew : (fun ν : ℝ => ‖W ν‖ ^ 2) = fun ν : ℝ => s ν ^ 2 * ‖J‖ ^ 2 := by
        ext ν
        rw [hW_eq ν, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hs ν), mul_pow, mul_comm]
      rw [hrew, integral_mul_const]
    rwa [heq] at hlim1
