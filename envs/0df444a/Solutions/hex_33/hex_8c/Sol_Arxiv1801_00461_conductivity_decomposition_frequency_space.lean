-- Prove2me | solution 1 for Arxiv1801_00461.conductivity_decomposition_frequency_space
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-02T22:00:34.167851+00:00
-- url     : https://prove2.me/submissions/16d24291-25fd-4d3f-9f36-d28eccda3fe2

import Mathlib
import Definitions.hex_02.hex_70.Def_Arxiv1801_00461_Basic

open MeasureTheory Filter Topology Arxiv1801_00461

private lemma tendsto_causalFT_atTop (g : ℝ → ℝ) :
    Tendsto (fun ω : ℝ => causalFT g ω) atTop (𝓝 0) := by
  let f : ℝ → ℂ := (Set.Ioi (0 : ℝ)).indicator (fun τ => (g τ : ℂ))
  have hrl : Tendsto (fun w : ℝ => ∫ τ : ℝ, Real.fourierChar (-(τ * w)) • f τ)
      (cocompact ℝ) (𝓝 0) :=
    Real.tendsto_integral_exp_smul_cocompact f
  have hle_cocompact : (atTop : Filter ℝ) ≤ cocompact ℝ := by
    intro s hs
    rcases Filter.mem_cocompact.mp hs with ⟨K, hK, hKs⟩
    rcases hK.bddAbove with ⟨R, hR⟩
    filter_upwards [Filter.eventually_gt_atTop R] with x hx
    exact hKs fun hxK => not_lt_of_ge (hR hxK) hx
  have hscale : Tendsto (fun ω : ℝ => ω / (2 * Real.pi)) atTop (cocompact ℝ) :=
    (Filter.Tendsto.atTop_div_const (by positivity) tendsto_id).mono_right hle_cocompact
  have hcomp := hrl.comp hscale
  refine hcomp.congr fun ω => ?_
  dsimp only [Function.comp_apply, causalFT, f]
  rw [← integral_indicator measurableSet_Ioi]
  congr 1 with τ
  by_cases hτ : τ ∈ Set.Ioi (0 : ℝ)
  · simp only [Set.indicator_of_mem hτ]
    rw [Circle.smul_def, Real.fourierChar_apply]
    have harg : (↑(2 * Real.pi * -(τ * (ω / (2 * Real.pi)))) : ℂ) * Complex.I =
        -(Complex.I * (ω : ℂ) * (τ : ℂ)) := by
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hr : 2 * Real.pi * -(τ * (ω / (2 * Real.pi))) = -(ω * τ) := by
        field_simp [hpi]
      rw [hr]
      push_cast
      ring
    rw [harg, smul_eq_mul, mul_comm]
  · simp [Set.indicator_of_notMem hτ]

private lemma integrableOn_causalFT_real (g : ℝ → ℝ) (hg : IntegrableOn g (Set.Ioi 0)) (ω : ℝ) :
    IntegrableOn (fun τ : ℝ => (g τ : ℂ) * Complex.exp (-(Complex.I * ω * τ))) (Set.Ioi 0) := by
  refine Integrable.mono' hg.norm ?_ ?_
  · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hg.aestronglyMeasurable).mul
      (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).neg)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun τ => ?_
    have hre : (-(Complex.I * (ω : ℂ) * (τ : ℂ))).re = 0 := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [norm_mul, Complex.norm_real, Complex.norm_exp, hre, Real.exp_zero, mul_one]

theorem solution (sigmaInf DeltaE E : ℝ → ℝ)
    (hInf : IntegrableOn sigmaInf (Set.Ioi 0))
    (hint : IntegrableOn (fun t => sigmaInf t * DeltaE t) (Set.Ioi 0)) (hDelta : ∃ t, DeltaE t ≠ 0)
    (hE : Integrable E) :
    (∀ ω : ℝ, fourierFT (freeCurrent sigmaInf DeltaE E) ω =
        (causalFT sigmaInf ω + condDev (fun t => sigmaInf t * DeltaE t) ω) * fourierFT E ω) ∧
    (∀ ω : ℝ, causalFT (condKernel sigmaInf DeltaE) ω =
        causalFT sigmaInf ω + condDev (fun t => sigmaInf t * DeltaE t) ω) ∧
    Tendsto (fun ω : ℝ => condDev (fun t => sigmaInf t * DeltaE t) ω) atTop (𝓝 0) ∧
    Tendsto (fun ω : ℝ => causalFT (condKernel sigmaInf DeltaE) ω - causalFT sigmaInf ω) atTop
      (𝓝 0) := by
  have hpart2 : ∀ ω : ℝ, causalFT (condKernel sigmaInf DeltaE) ω =
      causalFT sigmaInf ω + condDev (fun t => sigmaInf t * DeltaE t) ω := by
    intro ω
    unfold condKernel condDev causalFT
    have h1 := integrableOn_causalFT_real sigmaInf hInf ω
    have h2 := integrableOn_causalFT_real (fun t => sigmaInf t * DeltaE t) hint ω
    rw [← integral_add h1 h2]
    congr 1 with τ
    push_cast
    ring
  have hpart3 : Tendsto (fun ω : ℝ => condDev (fun t => sigmaInf t * DeltaE t) ω) atTop (𝓝 0) :=
    tendsto_causalFT_atTop (fun t => sigmaInf t * DeltaE t)
  have hpart4 : Tendsto (fun ω : ℝ => causalFT (condKernel sigmaInf DeltaE) ω - causalFT sigmaInf ω)
      atTop (𝓝 0) := by
    refine hpart3.congr fun ω => ?_
    rw [hpart2 ω, add_sub_cancel_left]
  have hK_int : IntegrableOn (condKernel sigmaInf DeltaE) (Set.Ioi 0) := by
    have hsum : IntegrableOn (fun t => sigmaInf t + sigmaInf t * DeltaE t) (Set.Ioi 0) :=
      hInf.add hint
    refine hsum.congr_fun (fun t _ => ?_) measurableSet_Ioi
    unfold condKernel
    ring
  have hpart1 : ∀ ω : ℝ, fourierFT (freeCurrent sigmaInf DeltaE E) ω =
      (causalFT sigmaInf ω + condDev (fun t => sigmaInf t * DeltaE t) ω) * fourierFT E ω := by
    intro ω
    rw [← hpart2 ω]
    unfold fourierFT freeCurrent causalFT
    set K := condKernel sigmaInf DeltaE
    set μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
    have hprod_int : Integrable
        (fun p : ℝ × ℝ => ((K p.2 * E (p.1 - p.2) : ℝ) : ℂ) * Complex.exp (-(Complex.I * ω * p.1)))
        (volume.prod μ) := by
      have hmeas_real : AEStronglyMeasurable
          (fun p : ℝ × ℝ => K p.2 * E (p.1 - p.2)) (volume.prod μ) :=
        hK_int.aestronglyMeasurable.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ)
          hE.aestronglyMeasurable
      have hmeas : AEStronglyMeasurable
          (fun p : ℝ × ℝ => ((K p.2 * E (p.1 - p.2) : ℝ) : ℂ) * Complex.exp (-(Complex.I * ω * p.1)))
          (volume.prod μ) :=
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hmeas_real).mul
          (Complex.continuous_exp.comp
            ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).neg)).aestronglyMeasurable
      have hprod_norm : Integrable (fun p : ℝ × ℝ => ‖K p.2‖ * ‖E (p.1 - p.2)‖) (volume.prod μ) := by
        have hmeas_norm : AEStronglyMeasurable
            (fun p : ℝ × ℝ => ‖K p.2‖ * ‖E (p.1 - p.2)‖) (volume.prod μ) :=
          hK_int.norm.aestronglyMeasurable.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ)
            hE.norm.aestronglyMeasurable
        rw [integrable_prod_iff' hmeas_norm]
        constructor
        · refine Filter.Eventually.of_forall fun τ => ?_
          exact (hE.norm.comp_sub_right τ).const_mul ‖K τ‖
        · have hinner_eq : (fun τ : ℝ => ∫ t : ℝ, ‖‖K τ‖ * ‖E (t - τ)‖‖) =
              fun τ : ℝ => ‖K τ‖ * ∫ t : ℝ, ‖E t‖ := by
            ext τ
            have hnorm_pos : ∀ t : ℝ, ‖‖K τ‖ * ‖E (t - τ)‖‖ = ‖K τ‖ * ‖E (t - τ)‖ := fun t => by
              rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
            simp_rw [hnorm_pos]
            rw [integral_const_mul, integral_sub_right_eq_self (fun t => ‖E t‖) τ]
          rw [hinner_eq]
          exact hK_int.norm.mul_const _
      refine hprod_norm.mono' hmeas ?_
      refine Filter.Eventually.of_forall fun p => ?_
      have hre : (-(Complex.I * (ω : ℂ) * (p.1 : ℂ))).re = 0 := by
        simp [Complex.mul_re, Complex.mul_im]
      rw [norm_mul, Complex.norm_real, Complex.norm_exp, hre, Real.exp_zero, mul_one,
          Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hstep1 : (∫ t : ℝ, ((∫ τ in Set.Ioi (0 : ℝ), K τ * E (t - τ) : ℝ) : ℂ) *
          Complex.exp (-(Complex.I * ω * t))) =
        ∫ t : ℝ, ∫ τ in Set.Ioi (0 : ℝ),
          ((K τ * E (t - τ) : ℝ) : ℂ) * Complex.exp (-(Complex.I * ω * t)) := by
      congr 1 with t
      rw [← Complex.ofRealCLM_apply]
      have hof : Complex.ofRealCLM (∫ τ in Set.Ioi (0 : ℝ), K τ * E (t - τ)) =
          ∫ τ in Set.Ioi (0 : ℝ), ((K τ * E (t - τ) : ℝ) : ℂ) := by
        by_cases hint_t : IntegrableOn (fun τ => K τ * E (t - τ)) (Set.Ioi 0)
        · exact (Complex.ofRealCLM.integral_comp_comm hint_t).symm
        · have hnot : ¬ IntegrableOn (fun τ => ((K τ * E (t - τ) : ℝ) : ℂ)) (Set.Ioi 0) := by
            intro h
            exact hint_t (Complex.reCLM.integrable_comp h)
          rw [integral_undef hint_t, integral_undef hnot, map_zero]
      rw [hof, ← integral_mul_const]
    rw [hstep1, integral_integral_swap hprod_int]
    have hstep2 : (∫ τ in Set.Ioi (0 : ℝ), ∫ t : ℝ,
          ((K τ * E (t - τ) : ℝ) : ℂ) * Complex.exp (-(Complex.I * ω * t))) =
        ∫ τ in Set.Ioi (0 : ℝ),
          ((K τ : ℂ) * Complex.exp (-(Complex.I * ω * τ))) *
            (∫ t : ℝ, (E (t - τ) : ℂ) * Complex.exp (-(Complex.I * ω * ((t - τ : ℝ) : ℂ)))) := by
      congr 1 with τ
      rw [← integral_const_mul]
      congr 1 with t
      have hexp : Complex.exp (-(Complex.I * (ω : ℂ) * (t : ℂ))) =
          Complex.exp (-(Complex.I * (ω : ℂ) * (τ : ℂ))) *
          Complex.exp (-(Complex.I * (ω : ℂ) * ((t - τ : ℝ) : ℂ))) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hexp]
      push_cast
      ring
    rw [hstep2]
    have hshift : ∀ τ : ℝ,
        (∫ t : ℝ, (E (t - τ) : ℂ) * Complex.exp (-(Complex.I * ω * ((t - τ : ℝ) : ℂ)))) =
        ∫ u : ℝ, (E u : ℂ) * Complex.exp (-(Complex.I * ω * u)) := by
      intro τ
      exact integral_sub_right_eq_self
        (fun u : ℝ => (E u : ℂ) * Complex.exp (-(Complex.I * ω * u))) τ
    simp_rw [hshift]
    rw [integral_mul_const]
  exact ⟨hpart1, hpart2, hpart3, hpart4⟩
