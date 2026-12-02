-- Prove2me | solution 1 for Arxiv1706_02824.eq21_fourth_order_coherence_factor
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-02T16:16:57.415804+00:00
-- url     : https://prove2.me/submissions/d51ca820-c950-4c05-a588-d3dcebdb9564

import Mathlib
import Definitions.hex_d6.hex_df.Def_Arxiv1706_02824_Basic

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped ComplexConjugate

open Arxiv1706_02824

private lemma integral_pow_four_gaussianReal_zero (v : NNReal) :
    ∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 v) = 3 * (∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 v)) ^ 2 := by
  by_cases hv : v = 0
  · subst hv; simp [gaussianReal_zero_var]
  have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hvar : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 v) = (v : ℝ) := by
    have h1 := variance_id_gaussianReal (μ := (0 : ℝ)) (v := v)
    rw [variance_eq_sub (memLp_id_gaussianReal 2)] at h1
    simpa [integral_id_gaussianReal] using h1
  rw [hvar]
  have hmem2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hmem3 : Integrable (fun x : ℝ => x ^ 3) (gaussianReal 0 v) := by
    have hm := memLp_id_gaussianReal (μ := (0 : ℝ)) (v := v) 3
    have hnorm := hm.integrable_norm_pow (by norm_num)
    refine hnorm.mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
    simp [Real.norm_eq_abs]
  have hmem4 : Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 v) := by
    have hm := memLp_id_gaussianReal (μ := (0 : ℝ)) (v := v) 4
    have hnorm := hm.integrable_norm_pow (by norm_num)
    refine hnorm.mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
    simp [Real.norm_eq_abs]
  have hdens : ∀ {g : ℝ → ℝ}, Integrable g (gaussianReal 0 v) →
      Integrable (fun x : ℝ => gaussianPDFReal 0 v x * g x) volume ∧
      ∫ x : ℝ, g x ∂(gaussianReal 0 v) = ∫ x : ℝ, gaussianPDFReal 0 v x * g x := by
    intro g hg
    rw [gaussianReal_of_var_ne_zero 0 hv] at hg ⊢
    have h1 := (integrable_withDensity_iff_integrable_smul₀' (measurable_gaussianPDF 0 v).aemeasurable
      (Eventually.of_forall fun _ => gaussianPDF_lt_top)).mp hg
    have h2 : (fun x : ℝ => (gaussianPDF 0 v x).toReal • g x) =
        (fun x : ℝ => gaussianPDFReal 0 v x * g x) := by
      ext x; simp [toReal_gaussianPDF]
    rw [h2] at h1
    refine ⟨h1, ?_⟩
    rw [integral_withDensity_eq_integral_toReal_smul₀ (measurable_gaussianPDF 0 v).aemeasurable
      (Eventually.of_forall fun _ => gaussianPDF_lt_top)]
    congr 1
  obtain ⟨hi2, heq2⟩ := hdens hmem2
  obtain ⟨hi3, _⟩ := hdens hmem3
  obtain ⟨hi4, heq4⟩ := hdens hmem4
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => -(v : ℝ) * (gaussianPDFReal 0 v t * t ^ 3))
      (gaussianPDFReal 0 v x * x ^ 4 - 3 * (v : ℝ) * (gaussianPDFReal 0 v x * x ^ 2)) x := by
    intro x
    have hpdf : HasDerivAt (gaussianPDFReal 0 v) (-(x / (v : ℝ)) * gaussianPDFReal 0 v x) x := by
      unfold gaussianPDFReal
      have harg : HasDerivAt (fun t : ℝ => -(t - 0) ^ 2 / (2 * (v : ℝ))) (-(x / (v : ℝ))) x := by
        have hd1 : HasDerivAt (fun t : ℝ => (t - 0) ^ 2) (2 * (x - 0) ^ (2 - 1) * 1) x :=
          ((hasDerivAt_id x).sub_const 0).pow 2
        have hd2 := (hd1.neg).div_const (2 * (v : ℝ))
        refine hd2.congr_deriv ?_
        field_simp [hvpos.ne']; ring
      have hd := (harg.exp).const_mul ((Real.sqrt (2 * π * (v : ℝ)))⁻¹)
      refine hd.congr_deriv ?_
      ring
    have hpow : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by
      simpa using (hasDerivAt_pow 3 x)
    have hmul := (hpdf.mul hpow).const_mul (-(v : ℝ))
    refine hmul.congr_deriv ?_
    field_simp [hvpos.ne']
    ring
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hderiv
    (hi4.sub (hi2.const_mul (3 * (v : ℝ)))) (hi3.const_mul (-(v : ℝ)))
  rw [integral_sub hi4 (hi2.const_mul (3 * (v : ℝ))), integral_const_mul] at hzero
  rw [← heq4, ← heq2, hvar] at hzero
  linarith

private lemma centered_gaussian_fourth_moment {Omega : Type*} [MeasurableSpace Omega]
    {P : Measure Omega} {Y : Omega → ℝ}
    (hG : HasGaussianLaw Y P) (h0 : ∫ w, Y w ∂P = 0) :
    ∫ w, Y w ^ 4 ∂P = 3 * (∫ w, Y w ^ 2 ∂P) ^ 2 := by
  have hmap := hG.map_eq_gaussianReal
  rw [h0] at hmap
  have h4 : ∫ w, Y w ^ 4 ∂P = ∫ x : ℝ, x ^ 4 ∂(P.map Y) :=
    (integral_map hG.aemeasurable (continuous_pow 4).aestronglyMeasurable).symm
  have h2 : ∫ w, Y w ^ 2 ∂P = ∫ x : ℝ, x ^ 2 ∂(P.map Y) :=
    (integral_map hG.aemeasurable (continuous_pow 2).aestronglyMeasurable).symm
  rw [h4, h2, hmap]
  exact integral_pow_four_gaussianReal_zero _

private lemma integrable_pow_four_of_gaussian {Omega : Type*} [MeasurableSpace Omega]
    {P : Measure Omega} {X : Omega → ℝ} (hX : HasGaussianLaw X P) :
    Integrable (fun w => X w ^ 4) P := by
  have hm := (hX.memLp (p := 4) (by norm_num)).integrable_norm_pow (by norm_num)
  refine hm.mono' (hX.aemeasurable.aestronglyMeasurable.pow 4) (Eventually.of_forall fun w => ?_)
  simp [Real.norm_eq_abs]

private lemma integrable_sq_mul_sq_of_gaussian {Omega : Type*} [MeasurableSpace Omega]
    {P : Measure Omega} {X Y : Omega → ℝ}
    (hX : HasGaussianLaw X P) (hY : HasGaussianLaw Y P) :
    Integrable (fun w => X w ^ 2 * Y w ^ 2) P := by
  have hdom : Integrable (fun w => X w ^ 4 + Y w ^ 4) P :=
    (integrable_pow_four_of_gaussian hX).add (integrable_pow_four_of_gaussian hY)
  refine hdom.mono'
    ((hX.aemeasurable.aestronglyMeasurable.pow 2).mul (hY.aemeasurable.aestronglyMeasurable.pow 2))
    (Eventually.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  nlinarith [sq_nonneg (X w ^ 2 - Y w ^ 2)]

private lemma gaussian_sq_mul_sq {Omega : Type*} [MeasurableSpace Omega]
    {P : Measure Omega} {X Y : Omega → ℝ}
    (hX : HasGaussianLaw X P) (hY : HasGaussianLaw Y P)
    (hadd : HasGaussianLaw (fun w => X w + Y w) P)
    (hsub : HasGaussianLaw (fun w => X w - Y w) P)
    (hX0 : ∫ w, X w ∂P = 0) (hY0 : ∫ w, Y w ∂P = 0) :
    ∫ w, X w ^ 2 * Y w ^ 2 ∂P =
      (∫ w, X w ^ 2 ∂P) * (∫ w, Y w ^ 2 ∂P) + 2 * (∫ w, X w * Y w ∂P) ^ 2 := by
  have hXi := hX.integrable
  have hYi := hY.integrable
  have hX2 : Integrable (fun w => X w ^ 2) P := hX.memLp_two.integrable_sq
  have hY2 : Integrable (fun w => Y w ^ 2) P := hY.memLp_two.integrable_sq
  have hXY : Integrable (fun w => X w * Y w) P := hX.memLp_two.integrable_mul hY.memLp_two
  have hX4 : Integrable (fun w => X w ^ 4) P := integrable_pow_four_of_gaussian hX
  have hY4 : Integrable (fun w => Y w ^ 4) P := integrable_pow_four_of_gaussian hY
  have hX2Y2 : Integrable (fun w => X w ^ 2 * Y w ^ 2) P := integrable_sq_mul_sq_of_gaussian hX hY
  have hadd4_int : Integrable (fun w => (X w + Y w) ^ 4) P := integrable_pow_four_of_gaussian hadd
  have hsub4_int : Integrable (fun w => (X w - Y w) ^ 4) P := integrable_pow_four_of_gaussian hsub
  have hadd0 : ∫ w, (X w + Y w) ∂P = 0 := by
    rw [integral_add hXi hYi, hX0, hY0, add_zero]
  have hsub0 : ∫ w, (X w - Y w) ∂P = 0 := by
    rw [integral_sub hXi hYi, hX0, hY0, sub_zero]
  have hmX := centered_gaussian_fourth_moment hX hX0
  have hmY := centered_gaussian_fourth_moment hY hY0
  have hmAdd := centered_gaussian_fourth_moment hadd hadd0
  have hmSub := centered_gaussian_fourth_moment hsub hsub0
  have hadd2 : ∫ w, (X w + Y w) ^ 2 ∂P =
      (∫ w, X w ^ 2 ∂P) + 2 * (∫ w, X w * Y w ∂P) + (∫ w, Y w ^ 2 ∂P) := by
    have hrew : (fun w => (X w + Y w) ^ 2) = fun w => (X w ^ 2 + 2 * (X w * Y w)) + Y w ^ 2 := by
      ext w; ring
    have hi1 : Integrable (fun w => X w ^ 2 + 2 * (X w * Y w)) P := hX2.add (hXY.const_mul 2)
    rw [hrew, integral_add hi1 hY2, integral_add hX2 (hXY.const_mul 2), integral_const_mul]
  have hsub2 : ∫ w, (X w - Y w) ^ 2 ∂P =
      (∫ w, X w ^ 2 ∂P) - 2 * (∫ w, X w * Y w ∂P) + (∫ w, Y w ^ 2 ∂P) := by
    have hrew : (fun w => (X w - Y w) ^ 2) = fun w => (X w ^ 2 - 2 * (X w * Y w)) + Y w ^ 2 := by
      ext w; ring
    have hi1 : Integrable (fun w => X w ^ 2 - 2 * (X w * Y w)) P := hX2.sub (hXY.const_mul 2)
    rw [hrew, integral_add hi1 hY2, integral_sub hX2 (hXY.const_mul 2), integral_const_mul]
  have hpol : ∫ w, ((X w + Y w) ^ 4 + (X w - Y w) ^ 4) ∂P =
      ∫ w, ((2 * X w ^ 4 + 12 * (X w ^ 2 * Y w ^ 2)) + 2 * Y w ^ 4) ∂P := by
    congr 1; ext w; ring
  have hrhs1 : Integrable (fun w => 2 * X w ^ 4 + 12 * (X w ^ 2 * Y w ^ 2)) P :=
    (hX4.const_mul 2).add (hX2Y2.const_mul 12)
  rw [integral_add hadd4_int hsub4_int, integral_add hrhs1 (hY4.const_mul 2),
    integral_add (hX4.const_mul 2) (hX2Y2.const_mul 12),
    integral_const_mul, integral_const_mul, integral_const_mul] at hpol
  rw [hmAdd, hmSub, hadd2, hsub2, hmX, hmY] at hpol
  linarith

private lemma circular_gaussian_fourth_moment {Omega ι : Type*} [MeasurableSpace Omega]
    {P : Measure Omega} {U : ι → Omega → ℂ} (hU : IsCircularGaussian P U) (i j : ι) :
    ∫ w, ‖U i w‖ ^ 2 * ‖U j w‖ ^ 2 ∂P =
      (∫ w, ‖U i w‖ ^ 2 ∂P) * (∫ w, ‖U j w‖ ^ 2 ∂P) +
        ‖∫ w, conj (U i w) * U j w ∂P‖ ^ 2 := by
  let A1 : Omega → ℝ := fun w => (U i w).re
  let B1 : Omega → ℝ := fun w => (U i w).im
  let A2 : Omega → ℝ := fun w => (U j w).re
  let B2 : Omega → ℝ := fun w => (U j w).im
  have hpair : HasGaussianLaw (fun w => (U i w, U j w)) P := hU.1.hasGaussianLaw_prodMk
  let Lre1 : ℂ × ℂ →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
  let Lim1 : ℂ × ℂ →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
  let Lre2 : ℂ × ℂ →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
  let Lim2 : ℂ × ℂ →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
  have hG : ∀ L : ℂ × ℂ →L[ℝ] ℝ, HasGaussianLaw (fun w => L (U i w, U j w)) P :=
    fun L => hpair.map_fun L
  have hA1 : HasGaussianLaw A1 P := hG Lre1
  have hB1 : HasGaussianLaw B1 P := hG Lim1
  have hA2 : HasGaussianLaw A2 P := hG Lre2
  have hB2 : HasGaussianLaw B2 P := hG Lim2
  have hre_int : ∀ {f : Omega → ℂ}, Integrable f P → (∫ w, f w ∂P).re = ∫ w, (f w).re ∂P :=
    fun hf => (Complex.reCLM.integral_comp_comm hf).symm
  have him_int : ∀ {f : Omega → ℂ}, Integrable f P → (∫ w, f w ∂P).im = ∫ w, (f w).im ∂P :=
    fun hf => (Complex.imCLM.integral_comp_comm hf).symm
  have hA1_0 : ∫ w, A1 w ∂P = 0 := by
    have h := congrArg Complex.re (hU.2.1 i)
    rw [hre_int (hU.1.hasGaussianLaw_eval i).integrable] at h
    simpa [A1] using h
  have hB1_0 : ∫ w, B1 w ∂P = 0 := by
    have h := congrArg Complex.im (hU.2.1 i)
    rw [him_int (hU.1.hasGaussianLaw_eval i).integrable] at h
    simpa [B1] using h
  have hA2_0 : ∫ w, A2 w ∂P = 0 := by
    have h := congrArg Complex.re (hU.2.1 j)
    rw [hre_int (hU.1.hasGaussianLaw_eval j).integrable] at h
    simpa [A2] using h
  have hB2_0 : ∫ w, B2 w ∂P = 0 := by
    have h := congrArg Complex.im (hU.2.1 j)
    rw [him_int (hU.1.hasGaussianLaw_eval j).integrable] at h
    simpa [B2] using h
  have hint_mul_re : ∀ {f g : Omega → ℝ}, HasGaussianLaw f P → HasGaussianLaw g P →
      Integrable (fun w => f w * g w) P := fun hf hg => hf.memLp_two.integrable_mul hg.memLp_two
  have hint_mul : ∀ k l : ι, Integrable (fun w => U k w * U l w) P := fun k l =>
    (hU.1.hasGaussianLaw_eval k).memLp_two.integrable_mul (hU.1.hasGaussianLaw_eval l).memLp_two
  have hAA_BB : ∀ k l : ι, ∫ w, (U k w).re * (U l w).re ∂P = ∫ w, (U k w).im * (U l w).im ∂P := by
    intro k l
    have h0 := congrArg Complex.re (hU.2.2 k l)
    rw [hre_int (hint_mul k l)] at h0
    have hrew : (fun w => (U k w * U l w).re) =
        fun w => (U k w).re * (U l w).re - (U k w).im * (U l w).im := by
      ext w; simp [Complex.mul_re]
    have hi_re : Integrable (fun w => (U k w).re * (U l w).re) P :=
      hint_mul_re ((hU.1.hasGaussianLaw_eval k).map_fun Complex.reCLM)
        ((hU.1.hasGaussianLaw_eval l).map_fun Complex.reCLM)
    have hi_im : Integrable (fun w => (U k w).im * (U l w).im) P :=
      hint_mul_re ((hU.1.hasGaussianLaw_eval k).map_fun Complex.imCLM)
        ((hU.1.hasGaussianLaw_eval l).map_fun Complex.imCLM)
    rw [hrew, integral_sub hi_re hi_im] at h0
    simp only [Complex.zero_re] at h0
    linarith
  have hAB_BA : ∫ w, A1 w * B2 w ∂P = -(∫ w, B1 w * A2 w ∂P) := by
    have h0 := congrArg Complex.im (hU.2.2 i j)
    rw [him_int (hint_mul i j)] at h0
    have hrew : (fun w => (U i w * U j w).im) = fun w => A1 w * B2 w + B1 w * A2 w := by
      ext w; simp [A1, B1, A2, B2, Complex.mul_im]
    rw [hrew, integral_add (hint_mul_re hA1 hB2) (hint_mul_re hB1 hA2)] at h0
    simp only [Complex.zero_im] at h0
    linarith
  have h11 : ∫ w, A1 w ^ 2 * A2 w ^ 2 ∂P =
      (∫ w, A1 w ^ 2 ∂P) * (∫ w, A2 w ^ 2 ∂P) + 2 * (∫ w, A1 w * A2 w ∂P) ^ 2 :=
    gaussian_sq_mul_sq hA1 hA2 (hG (Lre1 + Lre2)) (hG (Lre1 - Lre2)) hA1_0 hA2_0
  have h12 : ∫ w, A1 w ^ 2 * B2 w ^ 2 ∂P =
      (∫ w, A1 w ^ 2 ∂P) * (∫ w, B2 w ^ 2 ∂P) + 2 * (∫ w, A1 w * B2 w ∂P) ^ 2 :=
    gaussian_sq_mul_sq hA1 hB2 (hG (Lre1 + Lim2)) (hG (Lre1 - Lim2)) hA1_0 hB2_0
  have h21 : ∫ w, B1 w ^ 2 * A2 w ^ 2 ∂P =
      (∫ w, B1 w ^ 2 ∂P) * (∫ w, A2 w ^ 2 ∂P) + 2 * (∫ w, B1 w * A2 w ∂P) ^ 2 :=
    gaussian_sq_mul_sq hB1 hA2 (hG (Lim1 + Lre2)) (hG (Lim1 - Lre2)) hB1_0 hA2_0
  have h22 : ∫ w, B1 w ^ 2 * B2 w ^ 2 ∂P =
      (∫ w, B1 w ^ 2 ∂P) * (∫ w, B2 w ^ 2 ∂P) + 2 * (∫ w, B1 w * B2 w ∂P) ^ 2 :=
    gaussian_sq_mul_sq hB1 hB2 (hG (Lim1 + Lim2)) (hG (Lim1 - Lim2)) hB1_0 hB2_0
  have hnorm_sq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hi11 : Integrable (fun w => A1 w ^ 2 * A2 w ^ 2) P := integrable_sq_mul_sq_of_gaussian hA1 hA2
  have hi12 : Integrable (fun w => A1 w ^ 2 * B2 w ^ 2) P := integrable_sq_mul_sq_of_gaussian hA1 hB2
  have hi21 : Integrable (fun w => B1 w ^ 2 * A2 w ^ 2) P := integrable_sq_mul_sq_of_gaussian hB1 hA2
  have hi22 : Integrable (fun w => B1 w ^ 2 * B2 w ^ 2) P := integrable_sq_mul_sq_of_gaussian hB1 hB2
  have hi11_12 : Integrable (fun w => A1 w ^ 2 * A2 w ^ 2 + A1 w ^ 2 * B2 w ^ 2) P := hi11.add hi12
  have hi11_21 : Integrable (fun w =>
      (A1 w ^ 2 * A2 w ^ 2 + A1 w ^ 2 * B2 w ^ 2) + B1 w ^ 2 * A2 w ^ 2) P := hi11_12.add hi21
  have hLHS : ∫ w, ‖U i w‖ ^ 2 * ‖U j w‖ ^ 2 ∂P =
      (∫ w, A1 w ^ 2 * A2 w ^ 2 ∂P) + (∫ w, A1 w ^ 2 * B2 w ^ 2 ∂P) +
      (∫ w, B1 w ^ 2 * A2 w ^ 2 ∂P) + (∫ w, B1 w ^ 2 * B2 w ^ 2 ∂P) := by
    have hrew : (fun w => ‖U i w‖ ^ 2 * ‖U j w‖ ^ 2) =
        fun w => ((A1 w ^ 2 * A2 w ^ 2 + A1 w ^ 2 * B2 w ^ 2) +
          B1 w ^ 2 * A2 w ^ 2) + B1 w ^ 2 * B2 w ^ 2 := by
      ext w; simp only [A1, B1, A2, B2, hnorm_sq]; ring
    rw [hrew, integral_add hi11_21 hi22, integral_add hi11_12 hi21, integral_add hi11 hi12]
  have hI1 : ∫ w, ‖U i w‖ ^ 2 ∂P = (∫ w, A1 w ^ 2 ∂P) + (∫ w, B1 w ^ 2 ∂P) := by
    simp_rw [hnorm_sq]
    exact integral_add hA1.memLp_two.integrable_sq hB1.memLp_two.integrable_sq
  have hI2 : ∫ w, ‖U j w‖ ^ 2 ∂P = (∫ w, A2 w ^ 2 ∂P) + (∫ w, B2 w ^ 2 ∂P) := by
    simp_rw [hnorm_sq]
    exact integral_add hA2.memLp_two.integrable_sq hB2.memLp_two.integrable_sq
  have hconj_int : Integrable (fun w => conj (U i w) * U j w) P := by
    have hci : MemLp (fun w => conj (U i w)) 2 P :=
      ((hU.1.hasGaussianLaw_eval i).map_fun Complex.conjCLE.toContinuousLinearMap).memLp_two
    exact hci.integrable_mul (hU.1.hasGaussianLaw_eval j).memLp_two
  have hJre : (∫ w, conj (U i w) * U j w ∂P).re =
      (∫ w, A1 w * A2 w ∂P) + (∫ w, B1 w * B2 w ∂P) := by
    rw [hre_int hconj_int]
    have hrew : (fun w => (conj (U i w) * U j w).re) = fun w => A1 w * A2 w + B1 w * B2 w := by
      ext w; simp [A1, B1, A2, B2, Complex.mul_re]
    rw [hrew, integral_add (hint_mul_re hA1 hA2) (hint_mul_re hB1 hB2)]
  have hJim : (∫ w, conj (U i w) * U j w ∂P).im =
      (∫ w, A1 w * B2 w ∂P) - (∫ w, B1 w * A2 w ∂P) := by
    rw [him_int hconj_int]
    have hrew : (fun w => (conj (U i w) * U j w).im) = fun w => A1 w * B2 w - B1 w * A2 w := by
      ext w; simp [A1, B1, A2, B2, Complex.mul_im]; ring
    rw [hrew, integral_sub (hint_mul_re hA1 hB2) (hint_mul_re hB1 hA2)]
  have hEq1 : ∫ w, A1 w ^ 2 ∂P = ∫ w, B1 w ^ 2 ∂P := by
    simpa [A1, B1, sq] using hAA_BB i i
  have hEq2 : ∫ w, A2 w ^ 2 ∂P = ∫ w, B2 w ^ 2 ∂P := by
    simpa [A2, B2, sq] using hAA_BB j j
  have hEq12 : ∫ w, A1 w * A2 w ∂P = ∫ w, B1 w * B2 w ∂P := hAA_BB i j
  rw [hLHS, h11, h12, h21, h22, hI1, hI2, hnorm_sq, hJre, hJim, hEq1, hEq2, hEq12, hAB_BA]
  ring

private lemma mutualIntensity_diag {Omega : Type*} [MeasurableSpace Omega]
    (P : Measure Omega) (V : ℝ → Omega → ℂ) (x : ℝ) :
    mutualIntensity P V x x = ((meanIntensity P V x : ℝ) : ℂ) := by
  unfold mutualIntensity meanIntensity
  have hrew : (fun w => conj (V x w) * V x w) = fun w => ((‖V x w‖ ^ 2 : ℝ) : ℂ) := by
    ext w
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hrew, integral_complex_ofReal]

theorem solution {Omega : Type*} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (V : ℝ → Omega → ℂ) (hV : IsCircularGaussian P V)
    (x1 x2 : ℝ) (h1 : 0 < meanIntensity P V x1) (h2 : 0 < meanIntensity P V x2) :
    coherenceFactor22 P V x1 x2 = 1 + intensityCorrCoeff P V x1 x2 ∧
    1 ≤ coherenceFactor22 P V x1 x2 ∧ coherenceFactor22 P V x1 x2 ≤ 2 ∧
    (coherenceFactor22 P V x1 x2 = 2 ↔ ‖coherenceFactor11 P V x1 x2‖ = 1) ∧
    (coherenceFactor22 P V x1 x2 = 1 ↔ coherenceFactor11 P V x1 x2 = 0) ∧
    (coherenceFactor22 P V x1 x2 = 1 → intensityCorrCoeff P V x1 x2 = 0) := by
  have h4 := circular_gaussian_fourth_moment hV x1 x2
  have hcov : ∀ y1 y2, qmIntensityCov P V y1 y2 = ‖mutualIntensity P V y1 y2‖ ^ 2 := by
    intro y1 y2
    unfold qmIntensityCov meanIntensity mutualIntensity
    rw [circular_gaussian_fourth_moment hV y1 y2]; ring
  have hc22 : intensityCorrCoeff P V x1 x2 =
      ‖mutualIntensity P V x1 x2‖ ^ 2 / (meanIntensity P V x1 * meanIntensity P V x2) := by
    unfold intensityCorrCoeff
    rw [hcov x1 x2, hcov x1 x1, hcov x2 x2, mutualIntensity_diag, mutualIntensity_diag,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h1.le,
      Real.norm_of_nonneg h2.le, ← mul_pow, Real.sqrt_sq (mul_nonneg h1.le h2.le)]
  have hnorm_g11 : ‖coherenceFactor11 P V x1 x2‖ ^ 2 =
      ‖mutualIntensity P V x1 x2‖ ^ 2 / (meanIntensity P V x1 * meanIntensity P V x2) := by
    unfold coherenceFactor11
    rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
      div_pow, mul_pow, Real.sq_sqrt h1.le, Real.sq_sqrt h2.le]
  have h22_eq : coherenceFactor22 P V x1 x2 = 1 + intensityCorrCoeff P V x1 x2 := by
    unfold coherenceFactor22
    rw [h4, hc22]
    change (meanIntensity P V x1 * meanIntensity P V x2 + ‖mutualIntensity P V x1 x2‖ ^ 2) /
      (meanIntensity P V x1 * meanIntensity P V x2) = _
    have hprod : meanIntensity P V x1 * meanIntensity P V x2 ≠ 0 := (mul_pos h1 h2).ne'
    field_simp [hprod]
  have h22_g11 : coherenceFactor22 P V x1 x2 = 1 + ‖coherenceFactor11 P V x1 x2‖ ^ 2 := by
    rw [h22_eq, hc22, hnorm_g11]
  have hCS : ‖mutualIntensity P V x1 x2‖ ^ 2 ≤ meanIntensity P V x1 * meanIntensity P V x2 := by
    have hL1 : MemLp (fun w => ‖V x1 w‖) 2 P := (hV.1.hasGaussianLaw_eval x1).memLp_two.norm
    have hL2 : MemLp (fun w => ‖V x2 w‖) 2 P := (hV.1.hasGaussianLaw_eval x2).memLp_two.norm
    have hI12 : Integrable (fun w => ‖V x1 w‖ * ‖V x2 w‖) P := hL1.integrable_mul hL2
    have hJle : ‖mutualIntensity P V x1 x2‖ ≤ ∫ w, ‖V x1 w‖ * ‖V x2 w‖ ∂P := by
      unfold mutualIntensity
      calc ‖∫ w, conj (V x1 w) * V x2 w ∂P‖
          ≤ ∫ w, ‖conj (V x1 w) * V x2 w‖ ∂P := norm_integral_le_integral_norm _
        _ = ∫ w, ‖V x1 w‖ * ‖V x2 w‖ ∂P := by
            congr 1; ext w; rw [norm_mul, Complex.norm_conj]
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * meanIntensity P V x1 -
        2 * t * (∫ w, ‖V x1 w‖ * ‖V x2 w‖ ∂P) + meanIntensity P V x2 := by
      intro t
      have h0 : 0 ≤ ∫ w, (t * ‖V x1 w‖ - ‖V x2 w‖) ^ 2 ∂P :=
        integral_nonneg fun w => sq_nonneg _
      have hrew : (fun w => (t * ‖V x1 w‖ - ‖V x2 w‖) ^ 2) =
          fun w => (t ^ 2 * ‖V x1 w‖ ^ 2 - 2 * t * (‖V x1 w‖ * ‖V x2 w‖)) + ‖V x2 w‖ ^ 2 := by
        ext w; ring
      have hi1 : Integrable (fun w => t ^ 2 * ‖V x1 w‖ ^ 2 - 2 * t * (‖V x1 w‖ * ‖V x2 w‖)) P :=
        (hL1.integrable_sq.const_mul (t ^ 2)).sub (hI12.const_mul (2 * t))
      rw [hrew, integral_add hi1 hL2.integrable_sq,
        integral_sub (hL1.integrable_sq.const_mul (t ^ 2)) (hI12.const_mul (2 * t)),
        integral_const_mul, integral_const_mul] at h0
      exact h0
    have hspec := hquad ((∫ w, ‖V x1 w‖ * ‖V x2 w‖ ∂P) / meanIntensity P V x1)
    have hdisc : (∫ w, ‖V x1 w‖ * ‖V x2 w‖ ∂P) ^ 2 ≤
        meanIntensity P V x1 * meanIntensity P V x2 := by
      have hmul := mul_nonneg h1.le hspec
      have heq : meanIntensity P V x1 *
          (((∫ w, ‖V x1 w‖ * ‖V x2 w‖ ∂P) / meanIntensity P V x1) ^ 2 * meanIntensity P V x1 -
            2 * ((∫ w, ‖V x1 w‖ * ‖V x2 w‖ ∂P) / meanIntensity P V x1) *
              (∫ w, ‖V x1 w‖ * ‖V x2 w‖ ∂P) + meanIntensity P V x2) =
          meanIntensity P V x1 * meanIntensity P V x2 - (∫ w, ‖V x1 w‖ * ‖V x2 w‖ ∂P) ^ 2 := by
        field_simp [h1.ne']; ring
      linarith
    have hnn : 0 ≤ ‖mutualIntensity P V x1 x2‖ := norm_nonneg _
    nlinarith
  have hg11_le_one : ‖coherenceFactor11 P V x1 x2‖ ^ 2 ≤ 1 := by
    rw [hnorm_g11]
    exact (div_le_one (mul_pos h1 h2)).mpr hCS
  refine ⟨h22_eq, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h22_g11]; linarith [sq_nonneg ‖coherenceFactor11 P V x1 x2‖]
  · rw [h22_g11]; linarith
  · rw [h22_g11]
    constructor
    · intro h
      have hsq : ‖coherenceFactor11 P V x1 x2‖ ^ 2 = 1 := by linarith
      nlinarith [norm_nonneg (coherenceFactor11 P V x1 x2)]
    · intro h; rw [h]; norm_num
  · rw [h22_g11]
    constructor
    · intro h
      have hsq : ‖coherenceFactor11 P V x1 x2‖ ^ 2 = 0 := by linarith
      have hn : ‖coherenceFactor11 P V x1 x2‖ = 0 := sq_eq_zero_iff.mp hsq
      exact norm_eq_zero.mp hn
    · intro h; simp [h]
  · intro h; linarith [h22_eq]
