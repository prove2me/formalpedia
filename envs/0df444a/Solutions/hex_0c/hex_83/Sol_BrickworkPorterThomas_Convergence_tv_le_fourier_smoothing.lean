-- Prove2me | solution 1 for BrickworkPorterThomas.Convergence.tv_le_fourier_smoothing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:49:37.566001+00:00
-- url     : https://prove2.me/submissions/05528a69-80a8-4879-af6a-878614fc2875

import Mathlib
import Definitions.hex_db.hex_6d.Def_FoundationsRL_DECLower_tvDist
open MeasureTheory Set
namespace BPT_F2S
noncomputable def tri (a : ℝ) : ℝ := max (1 - |a|) 0
lemma tri_nonneg (a : ℝ) : 0 ≤ tri a := le_max_right _ _
lemma tri_le_one (a : ℝ) : tri a ≤ 1 := max_le (by linarith [abs_nonneg a]) zero_le_one
lemma continuous_tri : Continuous tri := by unfold tri; fun_prop
lemma tri_neg (a : ℝ) : tri (-a) = tri a := by simp [tri, abs_neg]
noncomputable def G (w : ℝ) : ℝ := ∫ a in (-1:ℝ)..1, tri a * Real.cos (w * a)
lemma continuous_G : Continuous G := by
  unfold G
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (by have := continuous_tri; fun_prop) _ _
lemma abs_G_le (w : ℝ) : |G w| ≤ 2 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1:ℝ)) (b := 1)
    (f := fun a => tri a * Real.cos (w * a)) (C := 1) (fun x _ => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (tri_nonneg x)]
      exact mul_le_one₀ (tri_le_one x) (abs_nonneg _) (Real.abs_cos_le_one _))
  rw [← Real.norm_eq_abs]; unfold G
  refine h.trans (le_of_eq ?_); norm_num
lemma G_closed (w : ℝ) (hw : w ≠ 0) : G w = 2 * (1 - Real.cos w) / w ^ 2 := by
  have hcont : Continuous fun a => tri a * Real.cos (w * a) := by
    have := continuous_tri; fun_prop
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun a => tri a * Real.cos (w * a)) volume a b :=
    fun a b => hcont.intervalIntegrable a b
  unfold G
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-1) 0) (hint 0 1)]
  have hneg : ∫ a in (-1:ℝ)..0, tri a * Real.cos (w * a) =
      ∫ a in (0:ℝ)..1, tri a * Real.cos (w * a) := by
    have := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := 1)
      (fun a => tri a * Real.cos (w * a))
    simp only [neg_zero] at this
    rw [← this]
    congr 1; funext a
    rw [tri_neg, mul_neg, Real.cos_neg]
  have hon : ∫ a in (0:ℝ)..1, tri a * Real.cos (w * a) =
      ∫ a in (0:ℝ)..1, (1 - a) * Real.cos (w * a) := by
    apply intervalIntegral.integral_congr
    intro a ha
    rw [uIcc_of_le zero_le_one] at ha
    simp only [tri, abs_of_nonneg ha.1]
    rw [max_eq_left (by linarith [ha.2])]
  have hftc : ∫ a in (0:ℝ)..1, (1 - a) * Real.cos (w * a) = (1 - Real.cos w) / w ^ 2 := by
    have hd : ∀ a ∈ uIcc (0:ℝ) 1, HasDerivAt
        (fun a => (1 - a) * Real.sin (w * a) / w - Real.cos (w * a) / w ^ 2)
        ((1 - a) * Real.cos (w * a)) a := by
      intro a _
      have hs := ((hasDerivAt_id a).const_mul w).sin
      have hc := ((hasDerivAt_id a).const_mul w).cos
      have := ((((hasDerivAt_id a).const_sub 1).mul hs).div_const w).sub (hc.div_const (w ^ 2))
      refine (this.congr_deriv ?_).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => by simp [id])
      simp only [id]
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
      apply Continuous.intervalIntegrable; fun_prop)]
    simp only [mul_zero, mul_one, Real.sin_zero, Real.cos_zero, sub_self, zero_mul, zero_div]
    field_simp
    ring
  rw [hneg, hon, hftc]; ring
lemma G_sq_bound (w : ℝ) : G w ^ 2 * (1 + w ^ 2) ≤ 32 := by
  have h2 := abs_G_le w
  have hG2 : G w ^ 2 ≤ 4 := by
    have := sq_abs (G w); nlinarith [abs_nonneg (G w)]
  rcases le_or_gt (w ^ 2) 1 with hw | hw
  · nlinarith [sq_nonneg (G w)]
  · have hw0 : w ≠ 0 := by rintro rfl; norm_num at hw
    have hc : G w * w ^ 2 = 2 * (1 - Real.cos w) := by
      rw [G_closed w hw0]; field_simp
    have hb : (G w * w ^ 2) ^ 2 ≤ 16 := by
      rw [hc]; nlinarith [Real.cos_le_one w, Real.neg_one_le_cos w]
    have : w ^ 2 ≤ (w ^ 2) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (G w), mul_le_mul_of_nonneg_left this (sq_nonneg (G w))]
lemma G_sq_abs_bound (w : ℝ) : |w| * G w ^ 2 * (1 + w ^ 2) ≤ 32 := by
  have h2 := abs_G_le w
  have hG2 : G w ^ 2 ≤ 4 := by
    have := sq_abs (G w); nlinarith [abs_nonneg (G w)]
  have hww : |w| ^ 2 = w ^ 2 := sq_abs w
  rcases le_or_gt (w ^ 2) 1 with hw | hw
  · have : |w| ≤ 1 := by nlinarith [abs_nonneg w]
    have h3 : |w| * G w ^ 2 ≤ 4 := by nlinarith [abs_nonneg w, sq_nonneg (G w)]
    nlinarith [abs_nonneg w, sq_nonneg (G w)]
  · have hw0 : w ≠ 0 := by rintro rfl; norm_num at hw
    have hc : G w * w ^ 2 = 2 * (1 - Real.cos w) := by
      rw [G_closed w hw0]; field_simp
    have hb : (G w * w ^ 2) ^ 2 ≤ 16 := by
      rw [hc]; nlinarith [Real.cos_le_one w, Real.neg_one_le_cos w]
    have ha1 : 1 ≤ |w| := by nlinarith [abs_nonneg w]
    have h4 : |w| * (1 + w ^ 2) ≤ 2 * (w ^ 2) ^ 2 := by
      have : |w| ≤ w ^ 2 := by nlinarith
      have : |w| * w ^ 2 ≤ w ^ 2 * w ^ 2 := by nlinarith [sq_nonneg w]
      nlinarith
    have : |w| * G w ^ 2 * (1 + w ^ 2) = G w ^ 2 * (|w| * (1 + w ^ 2)) := by ring
    rw [this]
    nlinarith [sq_nonneg (G w), mul_le_mul_of_nonneg_left h4 (sq_nonneg (G w))]
lemma integrable_G_sq : Integrable (fun w => G w ^ 2) := by
  refine (integrable_inv_one_add_sq.const_mul 32).mono' (show Continuous (fun w => G w ^ 2) by
    have := continuous_G; fun_prop).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun w => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  exact G_sq_bound w
lemma integrable_abs_G_sq : Integrable (fun w => |w| * G w ^ 2) := by
  refine (integrable_inv_one_add_sq.const_mul 32).mono'
    (show Continuous (fun w => |w| * G w ^ 2) by
    have := continuous_G; fun_prop).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun w => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  exact G_sq_abs_bound w
noncomputable def I0 : ℝ := ∫ w, G w ^ 2
lemma I0_pos : 0 < I0 := by
  unfold I0
  rw [integral_pos_iff_support_of_nonneg (fun w => sq_nonneg (G w)) integrable_G_sq]
  have hcont : Continuous fun w => G w ^ 2 := by have := continuous_G; fun_prop
  have hpi : G Real.pi ^ 2 ≠ 0 := by
    rw [G_closed _ Real.pi_ne_zero, Real.cos_pi]
    have := Real.pi_pos; positivity
  exact hcont.isOpen_support.measure_pos volume ⟨Real.pi, hpi⟩
end BPT_F2S
open MeasureTheory Set Complex
namespace BPT_F2S
noncomputable abbrev lam : Measure ℝ := volume.restrict (Icc (-1:ℝ) 1)
instance : IsFiniteMeasure lam := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
lemma lam_real_univ : lam.real univ = 2 := by
  simp [Measure.real, Real.volume_Icc]; norm_num
lemma G_eq_set (w : ℝ) : G w = ∫ a, tri a * Real.cos (w * a) ∂lam := by
  unfold G
  rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
lemma G_sq_prod (w : ℝ) : G w ^ 2 =
    ∫ z, (tri z.1 * Real.cos (w * z.1)) * (tri z.2 * Real.cos (w * z.2)) ∂(lam.prod lam) := by
  rw [integral_prod_mul (fun a => tri a * Real.cos (w * a)) (fun a => tri a * Real.cos (w * a)),
    ← G_eq_set]; ring
lemma cos_int (μ : Measure ℝ) [IsProbabilityMeasure μ] (x τ σ : ℝ) :
    ∫ y, Real.cos (((x - y) / σ) * τ) ∂μ =
      (Complex.exp (↑(x * τ / σ) * I) * charFun μ (-(τ / σ))).re := by
  have hint : Integrable (fun y : ℝ => Complex.exp (↑(((x - y) / σ) * τ) * I)) μ := by
    refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun y => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  rw [charFun_apply_real, ← integral_const_mul]
  have e : ∀ y : ℝ, Complex.exp (↑(x * τ / σ) * I) * Complex.exp (↑(-(τ / σ)) * ↑y * I) =
      Complex.exp (↑(((x - y) / σ) * τ) * I) := by
    intro y; rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [e]
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint]
  congr 1; funext y
  rw [Complex.reCLM_apply, Complex.exp_ofReal_mul_I_re]
lemma cos_diff (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (x τ σ : ℝ) :
    |∫ y, Real.cos (((x - y) / σ) * τ) ∂μ - ∫ y, Real.cos (((x - y) / σ) * τ) ∂ν| ≤
      ‖charFun μ (τ / σ) - charFun ν (τ / σ)‖ := by
  rw [cos_int μ, cos_int ν, ← Complex.sub_re, ← mul_sub]
  refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, charFun_neg, charFun_neg, ← map_sub,
    Complex.norm_conj]
lemma cont_charFun_diff (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Continuous fun t => ‖charFun μ t - charFun ν t‖ := by fun_prop
lemma charFun_diff_le (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (t : ℝ) : ‖charFun μ t - charFun ν t‖ ≤ 2 := by
  calc ‖charFun μ t - charFun ν t‖ ≤ ‖charFun μ t‖ + ‖charFun ν t‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add (norm_charFun_le_one t) (norm_charFun_le_one t)
    _ = 2 := by norm_num
noncomputable def Hf (x σ : ℝ) (y : ℝ) (z : ℝ × ℝ) : ℝ :=
  (tri z.1 * Real.cos (((x - y) / σ) * z.1)) * (tri z.2 * Real.cos (((x - y) / σ) * z.2))
lemma Hf_cont (x σ : ℝ) : Continuous fun p : ℝ × (ℝ × ℝ) => Hf x σ p.1 p.2 := by
  unfold Hf; have := continuous_tri; fun_prop
lemma Hf_le (x σ y : ℝ) (z : ℝ × ℝ) : ‖Hf x σ y z‖ ≤ 1 := by
  unfold Hf
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (tri_nonneg _),
    abs_of_nonneg (tri_nonneg _)]
  have h1 := tri_le_one z.1; have h2 := tri_le_one z.2
  have h3 := Real.abs_cos_le_one (((x - y) / σ) * z.1)
  have h4 := Real.abs_cos_le_one (((x - y) / σ) * z.2)
  have := tri_nonneg z.1; have := tri_nonneg z.2
  have := abs_nonneg (Real.cos (((x - y) / σ) * z.1))
  have := abs_nonneg (Real.cos (((x - y) / σ) * z.2))
  calc tri z.1 * |Real.cos ((x - y) / σ * z.1)| * (tri z.2 * |Real.cos ((x - y) / σ * z.2)|)
      ≤ 1 * 1 * (1 * 1) := by gcongr
    _ = 1 := by norm_num
lemma Hf_int (x σ : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Integrable (fun p : ℝ × (ℝ × ℝ) => Hf x σ p.1 p.2) (μ.prod (lam.prod lam)) :=
  Integrable.of_bound (Hf_cont x σ).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun p => Hf_le x σ p.1 p.2)
lemma Hf_int' (x σ : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Integrable (fun p : (ℝ × ℝ) × ℝ => Hf x σ p.2 p.1) ((lam.prod lam).prod μ) :=
  Integrable.of_bound ((Hf_cont x σ).comp continuous_swap).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun p => Hf_le x σ p.2 p.1)
lemma G_sq_integral (x σ : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∫ y, G ((x - y) / σ) ^ 2 ∂μ = ∫ z, ∫ y, Hf x σ y z ∂μ ∂(lam.prod lam) := by
  simp_rw [G_sq_prod]
  exact integral_integral_swap (f := fun y z => Hf x σ y z) (Hf_int x σ μ)
lemma inner_bound (x σ : ℝ) (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (z : ℝ × ℝ) :
    |∫ y, Hf x σ y z ∂μ - ∫ y, Hf x σ y z ∂ν| ≤
      (‖charFun μ ((z.1 + z.2) / σ) - charFun ν ((z.1 + z.2) / σ)‖ +
        ‖charFun μ ((z.1 - z.2) / σ) - charFun ν ((z.1 - z.2) / σ)‖) / 2 := by
  have hdec : ∀ y, Hf x σ y z = (tri z.1 * tri z.2 / 2) *
      (Real.cos (((x - y) / σ) * (z.1 + z.2)) + Real.cos (((x - y) / σ) * (z.1 - z.2))) := by
    intro y; unfold Hf
    rw [show ((x - y) / σ) * (z.1 + z.2) = ((x - y) / σ) * z.1 + ((x - y) / σ) * z.2 by ring,
      show ((x - y) / σ) * (z.1 - z.2) = ((x - y) / σ) * z.1 - ((x - y) / σ) * z.2 by ring,
      Real.cos_add, Real.cos_sub]; ring
  have hci : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (τ : ℝ),
      Integrable (fun y => Real.cos (((x - y) / σ) * τ)) ρ := fun ρ _ τ =>
    Integrable.of_bound (by fun_prop) 1
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hI : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ], ∫ y, Hf x σ y z ∂ρ =
      (tri z.1 * tri z.2 / 2) * (∫ y, Real.cos (((x - y) / σ) * (z.1 + z.2)) ∂ρ +
        ∫ y, Real.cos (((x - y) / σ) * (z.1 - z.2)) ∂ρ) := by
    intro ρ _
    simp_rw [hdec]
    rw [integral_const_mul, integral_add (hci ρ _) (hci ρ _)]
  rw [hI μ, hI ν]
  have h1 := cos_diff μ ν x (z.1 + z.2) σ
  have h2 := cos_diff μ ν x (z.1 - z.2) σ
  have ht0 : 0 ≤ tri z.1 * tri z.2 := mul_nonneg (tri_nonneg _) (tri_nonneg _)
  have ht1 : tri z.1 * tri z.2 ≤ 1 := mul_le_one₀ (tri_le_one _) (tri_nonneg _) (tri_le_one _)
  set D1 := ∫ y, Real.cos (((x - y) / σ) * (z.1 + z.2)) ∂μ -
    ∫ y, Real.cos (((x - y) / σ) * (z.1 + z.2)) ∂ν
  set D2 := ∫ y, Real.cos (((x - y) / σ) * (z.1 - z.2)) ∂μ -
    ∫ y, Real.cos (((x - y) / σ) * (z.1 - z.2)) ∂ν
  have e : tri z.1 * tri z.2 / 2 * (∫ y, Real.cos (((x - y) / σ) * (z.1 + z.2)) ∂μ +
        ∫ y, Real.cos (((x - y) / σ) * (z.1 - z.2)) ∂μ) -
      tri z.1 * tri z.2 / 2 * (∫ y, Real.cos (((x - y) / σ) * (z.1 + z.2)) ∂ν +
        ∫ y, Real.cos (((x - y) / σ) * (z.1 - z.2)) ∂ν) =
      tri z.1 * tri z.2 / 2 * (D1 + D2) := by simp only [D1, D2]; ring
  rw [e, abs_mul, abs_of_nonneg (by positivity)]
  have : |D1 + D2| ≤ |D1| + |D2| := abs_add_le _ _
  have hD : 0 ≤ |D1 + D2| := abs_nonneg _
  calc tri z.1 * tri z.2 / 2 * |D1 + D2| ≤ 1 / 2 * |D1 + D2| := by gcongr
    _ ≤ _ := by linarith
lemma conv_bound (h : ℝ → ℝ) (hc : Continuous h) (h0 : ∀ t, 0 ≤ h t) (hb : ∀ t, h t ≤ 2)
    (e : ℝ) (he : e = 1 ∨ e = -1) :
    ∫ z, h (z.1 + e * z.2) ∂(lam.prod lam) ≤ 2 * ∫ τ in (-2:ℝ)..2, h τ := by
  have hint : Integrable (fun z : ℝ × ℝ => h (z.1 + e * z.2)) (lam.prod lam) :=
    Integrable.of_bound (by fun_prop) 2 (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 _)]; exact hb _)
  rw [integral_prod _ hint]
  have hin : ∀ a ∈ Icc (-1:ℝ) 1, ∫ b, h (a + e * b) ∂lam ≤ ∫ τ in (-2:ℝ)..2, h τ := by
    intro a ha
    have e1 : ∫ b, h (a + e * b) ∂lam = ∫ τ in (a - 1)..(a + 1), h τ := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
      rcases he with rfl | rfl
      · simp only [one_mul]
        rw [intervalIntegral.integral_comp_add_left]; ring_nf
      · simp only [neg_one_mul, ← sub_eq_add_neg]
        rw [intervalIntegral.integral_comp_sub_left]; ring_nf
    rw [e1]
    apply intervalIntegral.integral_mono_interval (by linarith [ha.1]) (by linarith)
      (by linarith [ha.2])
    · exact Filter.Eventually.of_forall fun t => h0 t
    · exact hc.intervalIntegrable _ _
  have hout : Integrable (fun a => ∫ b, h (a + e * b) ∂lam) lam := hint.integral_prod_left
  calc ∫ a, ∫ b, h (a + e * b) ∂lam ∂lam ≤ ∫ a, (∫ τ in (-2:ℝ)..2, h τ) ∂lam := by
        apply setIntegral_mono_on hout (integrable_const _) measurableSet_Icc hin
    _ = 2 * ∫ τ in (-2:ℝ)..2, h τ := by
        rw [integral_const, smul_eq_mul, lam_real_univ]
lemma pointwise_density_bound (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (σ : ℝ) (hσ : 0 < σ) (x : ℝ) :
    |∫ y, G ((x - y) / σ) ^ 2 ∂μ - ∫ y, G ((x - y) / σ) ^ 2 ∂ν| ≤
      2 * σ * ∫ t in Icc (-(2 / σ)) (2 / σ), ‖charFun μ t - charFun ν t‖ := by
  have hz : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ],
      Integrable (fun z => ∫ y, Hf x σ y z ∂ρ) (lam.prod lam) := fun ρ _ =>
    (Hf_int' x σ ρ).integral_prod_left
  rw [G_sq_integral, G_sq_integral, ← integral_sub (hz μ) (hz ν)]
  set h : ℝ → ℝ := fun τ => ‖charFun μ (τ / σ) - charFun ν (τ / σ)‖ with hh
  have hcont : Continuous h := by
    have := cont_charFun_diff μ ν; rw [hh]; fun_prop
  have h0 : ∀ t, 0 ≤ h t := fun t => norm_nonneg _
  have hb : ∀ t, h t ≤ 2 := fun t => charFun_diff_le μ ν _
  have hg : Integrable (fun z : ℝ × ℝ => (h (z.1 + 1 * z.2) + h (z.1 + (-1) * z.2)) / 2)
      (lam.prod lam) :=
    Integrable.of_bound (by fun_prop) 2 (Filter.Eventually.of_forall fun z => by
      have a1 := h0 (z.1 + 1 * z.2); have a2 := h0 (z.1 + (-1) * z.2)
      have b1 := hb (z.1 + 1 * z.2); have b2 := hb (z.1 + (-1) * z.2)
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith)
  have step1 : |∫ z, (∫ y, Hf x σ y z ∂μ - ∫ y, Hf x σ y z ∂ν) ∂(lam.prod lam)| ≤
      ∫ z, (h (z.1 + 1 * z.2) + h (z.1 + (-1) * z.2)) / 2 ∂(lam.prod lam) := by
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le hg
    refine Filter.Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs]
    refine (inner_bound x σ μ ν z).trans (le_of_eq ?_)
    simp only [hh, one_mul, neg_one_mul, ← sub_eq_add_neg]
  have hint1 : Integrable (fun z : ℝ × ℝ => h (z.1 + 1 * z.2)) (lam.prod lam) :=
    Integrable.of_bound (by fun_prop) 2 (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 _)]; exact hb _)
  have hint2 : Integrable (fun z : ℝ × ℝ => h (z.1 + (-1) * z.2)) (lam.prod lam) :=
    Integrable.of_bound (by fun_prop) 2 (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 _)]; exact hb _)
  have step2 : ∫ z, (h (z.1 + 1 * z.2) + h (z.1 + (-1) * z.2)) / 2 ∂(lam.prod lam) ≤
      2 * ∫ τ in (-2:ℝ)..2, h τ := by
    rw [integral_div, integral_add hint1 hint2]
    have c1 := conv_bound h hcont h0 hb 1 (Or.inl rfl)
    have c2 := conv_bound h hcont h0 hb (-1) (Or.inr rfl)
    linarith
  have step3 : ∫ τ in (-2:ℝ)..2, h τ = σ * ∫ t in Icc (-(2 / σ)) (2 / σ),
      ‖charFun μ t - charFun ν t‖ := by
    rw [hh, intervalIntegral.integral_comp_div (fun t => ‖charFun μ t - charFun ν t‖) hσ.ne',
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
        (by linarith [show 0 < 2 / σ by positivity]), neg_div, smul_eq_mul]
  rw [step3] at step2
  linarith
end BPT_F2S
open MeasureTheory Set
namespace BPT_F2S
noncomputable def ρ (u : ℝ) : ℝ := G u ^ 2 / I0
lemma ρ_nonneg (u : ℝ) : 0 ≤ ρ u := div_nonneg (sq_nonneg _) I0_pos.le
lemma integrable_ρ : Integrable ρ := integrable_G_sq.div_const _
lemma integrable_abs_ρ : Integrable fun u => |u| * ρ u := by
  have := integrable_abs_G_sq.div_const I0
  refine this.congr (Filter.Eventually.of_forall fun u => ?_)
  simp only [ρ]; ring
lemma integral_ρ : ∫ u, ρ u = 1 := by
  unfold ρ; rw [integral_div]; exact div_self I0_pos.ne'
lemma lintegral_ρ : ∫⁻ u, ENNReal.ofReal (ρ u) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_ρ
    (Filter.Eventually.of_forall ρ_nonneg), integral_ρ, ENNReal.ofReal_one]
noncomputable def mZ0 : ℝ := ∫ u, |u| * ρ u
lemma mZ0_nonneg : 0 ≤ mZ0 := integral_nonneg fun u => mul_nonneg (abs_nonneg u) (ρ_nonneg u)
lemma measurable_ρ : Measurable ρ := by
  unfold ρ; have := continuous_G; exact (by fun_prop : Continuous fun u => G u ^ 2 / I0).measurable
lemma lintegral_ρ_abs (c : ℝ) (hc : 0 ≤ c) :
    ∫⁻ u, ENNReal.ofReal (ρ u) * ENNReal.ofReal (c * |u|) = ENNReal.ofReal (c * mZ0) := by
  have e : ∀ u, ENNReal.ofReal (ρ u) * ENNReal.ofReal (c * |u|) =
      ENNReal.ofReal (c * (|u| * ρ u)) := by
    intro u; rw [← ENNReal.ofReal_mul (ρ_nonneg u)]; ring_nf
  simp_rw [e]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_abs_ρ.const_mul c)
    (Filter.Eventually.of_forall fun u => by have := ρ_nonneg u; positivity), integral_const_mul]
  rfl
noncomputable def fd (μ : Measure ℝ) (σ x : ℝ) : ℝ := ∫ y, G ((x - y) / σ) ^ 2 / (I0 * σ) ∂μ
lemma G_sq_le (w : ℝ) : G w ^ 2 ≤ 4 := by
  have h2 := abs_G_le w
  have := sq_abs (G w); nlinarith [abs_nonneg (G w)]
lemma kint (μ : Measure ℝ) [IsProbabilityMeasure μ] (σ x : ℝ) (hσ : 0 < σ) :
    Integrable (fun y => G ((x - y) / σ) ^ 2 / (I0 * σ)) μ := by
  have := continuous_G
  refine Integrable.of_bound (by fun_prop) (4 / (I0 * σ)) (Filter.Eventually.of_forall fun y => ?_)
  have hI := I0_pos
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right (G_sq_le _) (by positivity)
lemma fd_nonneg (μ : Measure ℝ) (σ x : ℝ) (hσ : 0 < σ) : 0 ≤ fd μ σ x :=
  integral_nonneg fun y => by have := I0_pos; positivity
lemma fd_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (σ x : ℝ) (hσ : 0 < σ) :
    fd μ σ x ≤ 4 / (I0 * σ) := by
  have hI := I0_pos
  calc fd μ σ x ≤ ∫ _y, 4 / (I0 * σ) ∂μ := integral_mono (kint μ σ x hσ) (integrable_const _)
        fun y => div_le_div_of_nonneg_right (G_sq_le _) (by positivity)
    _ = 4 / (I0 * σ) := by simp
lemma fd_cont (μ : Measure ℝ) [IsProbabilityMeasure μ] (σ : ℝ) (hσ : 0 < σ) :
    Continuous (fd μ σ) := by
  have := continuous_G
  have hI := I0_pos
  unfold fd
  refine continuous_of_dominated (bound := fun _ => 4 / (I0 * σ)) (fun x => (by fun_prop :
    Continuous fun y => G ((x - y) / σ) ^ 2 / (I0 * σ)).aestronglyMeasurable) (fun x =>
    Filter.Eventually.of_forall fun y => ?_) (integrable_const _)
    (Filter.Eventually.of_forall fun y => by fun_prop)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right (G_sq_le _) (by positivity)
lemma fd_diff (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (σ : ℝ) (hσ : 0 < σ) (x : ℝ) :
    |fd μ σ x - fd ν σ x| ≤ 2 / I0 * ∫ t in Icc (-(2 / σ)) (2 / σ), ‖charFun μ t - charFun ν t‖ := by
  have hI := I0_pos
  unfold fd
  rw [integral_div, integral_div, ← sub_div, abs_div, abs_of_pos (mul_pos hI hσ),
    div_le_iff₀ (mul_pos hI hσ)]
  refine (pointwise_density_bound μ ν σ hσ x).trans (le_of_eq ?_)
  field_simp
lemma lintegral_affine (F : ℝ → ENNReal) (hF : Measurable F) (y σ : ℝ) (hσ : 0 < σ) :
    ∫⁻ x, F x = ENNReal.ofReal σ * ∫⁻ u, F (y + σ * u) := by
  have h1 : ∫⁻ u, F (y + σ * u) = ∫⁻ v, F (y + v) ∂(Measure.map (σ * ·) volume) :=
    (lintegral_map (f := fun v => F (y + v)) (hF.comp (measurable_const_add y))
      (measurable_const_mul σ)).symm
  rw [Real.map_volume_mul_left hσ.ne', lintegral_smul_measure, lintegral_add_left_eq_self] at h1
  rw [h1, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul hσ.le, abs_of_pos (inv_pos.mpr hσ),
    mul_inv_cancel₀ hσ.ne', ENNReal.ofReal_one, one_mul]
lemma rep (μ : Measure ℝ) [IsProbabilityMeasure μ] (σ : ℝ) (hσ : 0 < σ) (s : Set ℝ)
    (hs : MeasurableSet s) :
    ∫⁻ x in s, ENNReal.ofReal (fd μ σ x) =
      ∫⁻ u, ENNReal.ofReal (ρ u) * μ ((fun y => y + σ * u) ⁻¹' s) := by
  have hI := I0_pos
  have hGc := continuous_G
  have e1 : ∀ x, ENNReal.ofReal (fd μ σ x) =
      ∫⁻ y, ENNReal.ofReal (G ((x - y) / σ) ^ 2 / (I0 * σ)) ∂μ := fun x =>
    ofReal_integral_eq_lintegral_ofReal (kint μ σ x hσ)
      (Filter.Eventually.of_forall fun y => by positivity)
  simp_rw [e1]
  have hk : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (G ((p.1 - p.2) / σ) ^ 2 / (I0 * σ)) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ => G ((p.1 - p.2) / σ) ^ 2 / (I0 * σ)).measurable.ennreal_ofReal
  rw [lintegral_lintegral_swap hk.aemeasurable]
  have e2 : ∀ y, ∫⁻ x in s, ENNReal.ofReal (G ((x - y) / σ) ^ 2 / (I0 * σ)) =
      ∫⁻ u, ENNReal.ofReal (ρ u) * s.indicator 1 (y + σ * u) := by
    intro y
    have hm : Measurable fun x => ENNReal.ofReal (G ((x - y) / σ) ^ 2 / (I0 * σ)) :=
      (by fun_prop : Continuous fun x => G ((x - y) / σ) ^ 2 / (I0 * σ)).measurable.ennreal_ofReal
    rw [← lintegral_indicator hs, lintegral_affine _ (hm.indicator hs) y σ hσ,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1; funext u
    by_cases hu : y + σ * u ∈ s
    · rw [indicator_of_mem hu, indicator_of_mem hu, Pi.one_apply, mul_one,
        ← ENNReal.ofReal_mul hσ.le]
      congr 1
      have : (y + σ * u - y) / σ = u := by field_simp; ring
      rw [this, ρ]; field_simp
    · rw [indicator_of_notMem hu, indicator_of_notMem hu, mul_zero, mul_zero]
  simp_rw [e2]
  have hm2 : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (ρ p.2) * s.indicator 1 (p.1 + σ * p.2) :=
    measurable_ρ.comp measurable_snd |>.ennreal_ofReal |>.mul
      ((measurable_one.indicator hs).comp (by fun_prop))
  rw [lintegral_lintegral_swap hm2.aemeasurable]
  congr 1; funext u
  rw [lintegral_const_mul' (ENNReal.ofReal (ρ u)) (fun x => s.indicator 1 (x + σ * u))
    ENNReal.ofReal_ne_top]
  congr 1
  rw [← lintegral_indicator_one (hs.preimage (by fun_prop : Measurable fun y : ℝ => y + σ * u))]
  rfl
lemma le_tv (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (s : Set ℝ)
    (hs : MeasurableSet s) :
    |(μ s).toReal - (ν s).toReal| ≤ FoundationsRL.DECLower.tvDist μ ν := by
  unfold FoundationsRL.DECLower.tvDist
  have hb : BddAbove (Set.range fun s : {s : Set ℝ // MeasurableSet s} =>
      |(μ s.1).toReal - (ν s.1).toReal|) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨s, rfl⟩
    have h1 := ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one : μ s.1 ≤ 1)
    have h2 := ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one : ν s.1 ≤ 1)
    simp only [ENNReal.toReal_one] at h1 h2
    rw [abs_le]; constructor <;> linarith [ENNReal.toReal_nonneg (a := μ s.1),
      ENNReal.toReal_nonneg (a := ν s.1)]
  exact le_ciSup (f := fun s : {s : Set ℝ // MeasurableSet s} =>
      |(μ s.1).toReal - (ν s.1).toReal|) hb ⟨s, hs⟩
lemma ennle (a b : ENNReal) (ha : a ≠ ⊤) (hb : b ≠ ⊤) (c : ℝ) (hc : 0 ≤ c)
    (h : a.toReal ≤ b.toReal + c) : a ≤ b + ENNReal.ofReal c := by
  rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg hc]
  exact ENNReal.ofReal_le_ofReal h
lemma toReal_le_add (a b : ENNReal) (hb : b ≠ ⊤) (c : ℝ) (hc : 0 ≤ c)
    (h : a ≤ b + ENNReal.ofReal c) : a.toReal ≤ b.toReal + c := by
  have := ENNReal.toReal_mono (by finiteness) h
  rwa [ENNReal.toReal_add hb ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hc] at this
lemma P_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (σ : ℝ) (hσ : 0 < σ) (s : Set ℝ)
    (hs : MeasurableSet s) : ∫⁻ x in s, ENNReal.ofReal (fd μ σ x) ≤ 1 := by
  rw [rep μ σ hσ s hs]
  calc ∫⁻ u, ENNReal.ofReal (ρ u) * μ ((fun y => y + σ * u) ⁻¹' s)
      ≤ ∫⁻ u, ENNReal.ofReal (ρ u) * 1 := lintegral_mono fun u => by gcongr; exact prob_le_one
    _ = 1 := by simp only [mul_one]; exact lintegral_ρ
lemma closeA (μ : Measure ℝ) [IsProbabilityMeasure μ] (σ : ℝ) (hσ : 0 < σ) (Lip : ℝ)
    (hLip : 0 ≤ Lip)
    (hsμ : ∀ t : ℝ, FoundationsRL.DECLower.tvDist μ (μ.map (· + t)) ≤ Lip * |t|)
    (s : Set ℝ) (hs : MeasurableSet s) :
    |(μ s).toReal - (∫⁻ x in s, ENNReal.ofReal (fd μ σ x)).toReal| ≤ Lip * σ * mZ0 := by
  have hPfin : ∫⁻ x in s, ENNReal.ofReal (fd μ σ x) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (P_le_one μ σ hσ s hs)
  rw [rep μ σ hσ s hs] at hPfin ⊢
  have hpt : ∀ u, μ s ≤ μ ((fun y => y + σ * u) ⁻¹' s) + ENNReal.ofReal (Lip * σ * |u|) ∧
      μ ((fun y => y + σ * u) ⁻¹' s) ≤ μ s + ENNReal.ofReal (Lip * σ * |u|) := by
    intro u
    have hmeas : Measurable fun y : ℝ => y + σ * u := by fun_prop
    have hmap : (μ.map (· + σ * u)) s = μ ((fun y => y + σ * u) ⁻¹' s) :=
      Measure.map_apply hmeas hs
    have : IsProbabilityMeasure (μ.map (· + σ * u)) :=
      Measure.isProbabilityMeasure_map hmeas.aemeasurable
    have h1 := (le_tv μ (μ.map (· + σ * u)) s hs).trans (hsμ (σ * u))
    rw [hmap, abs_mul, abs_of_pos hσ, ← mul_assoc] at h1
    rw [abs_le] at h1
    have hc : 0 ≤ Lip * σ * |u| := by positivity
    exact ⟨ennle _ _ (measure_ne_top _ _) (measure_ne_top _ _) _ hc (by linarith),
      ennle _ _ (measure_ne_top _ _) (measure_ne_top _ _) _ hc (by linarith)⟩
  have hm2 : Measurable fun u => ENNReal.ofReal (ρ u) * ENNReal.ofReal (Lip * σ * |u|) :=
    measurable_ρ.ennreal_ofReal.mul (by fun_prop : Measurable fun u : ℝ => Lip * σ * |u|).ennreal_ofReal
  have hcm : ∫⁻ u, ENNReal.ofReal (ρ u) * μ s = μ s := by
    rw [lintegral_mul_const _ measurable_ρ.ennreal_ofReal, lintegral_ρ, one_mul]
  have hup : μ s ≤ (∫⁻ u, ENNReal.ofReal (ρ u) * μ ((fun y => y + σ * u) ⁻¹' s)) +
      ENNReal.ofReal (Lip * σ * mZ0) := by
    calc μ s = ∫⁻ u, ENNReal.ofReal (ρ u) * μ s := hcm.symm
      _ ≤ ∫⁻ u, (ENNReal.ofReal (ρ u) * μ ((fun y => y + σ * u) ⁻¹' s) +
          ENNReal.ofReal (ρ u) * ENNReal.ofReal (Lip * σ * |u|)) :=
          lintegral_mono fun u => by rw [← mul_add]; gcongr; exact (hpt u).1
      _ = _ := by rw [lintegral_add_right _ hm2, lintegral_ρ_abs (Lip * σ) (by positivity)]
  have hdown : ∫⁻ u, ENNReal.ofReal (ρ u) * μ ((fun y => y + σ * u) ⁻¹' s) ≤
      μ s + ENNReal.ofReal (Lip * σ * mZ0) := by
    calc ∫⁻ u, ENNReal.ofReal (ρ u) * μ ((fun y => y + σ * u) ⁻¹' s)
        ≤ ∫⁻ u, (ENNReal.ofReal (ρ u) * μ s +
          ENNReal.ofReal (ρ u) * ENNReal.ofReal (Lip * σ * |u|)) :=
          lintegral_mono fun u => by rw [← mul_add]; gcongr; exact (hpt u).2
      _ = _ := by rw [lintegral_add_right _ hm2, hcm, lintegral_ρ_abs (Lip * σ) (by positivity)]
  have hc : 0 ≤ Lip * σ * mZ0 := by have := mZ0_nonneg; positivity
  have r1 := toReal_le_add _ _ hPfin _ hc hup
  have r2 := toReal_le_add _ _ (measure_ne_top _ _) _ hc hdown
  rw [abs_le]; constructor <;> linarith
lemma tailP (μ : Measure ℝ) [IsProbabilityMeasure μ] (σ : ℝ) (hσ : 0 < σ) (A : ℝ) (hA : 0 < A) :
    ∫⁻ x in (Icc (-A) A)ᶜ, ENNReal.ofReal (fd μ σ x) ≤
      μ {x | A / 2 < |x|} + ENNReal.ofReal (2 * σ / A * mZ0) := by
  rw [rep μ σ hσ _ measurableSet_Icc.compl]
  have hpt : ∀ u, μ ((fun y => y + σ * u) ⁻¹' (Icc (-A) A)ᶜ) ≤
      μ {x | A / 2 < |x|} + ENNReal.ofReal (2 * σ / A * |u|) := by
    intro u
    by_cases h : A / 2 ≤ σ * |u|
    · have h1 : 1 ≤ ENNReal.ofReal (2 * σ / A * |u|) := by
        rw [← ENNReal.ofReal_one]; apply ENNReal.ofReal_le_ofReal
        rw [div_mul_eq_mul_div, le_div_iff₀ hA]; linarith
      exact prob_le_one.trans (h1.trans le_add_self)
    · push Not at h
      refine (measure_mono ?_).trans le_self_add
      intro y hy
      simp only [mem_preimage, mem_compl_iff, mem_Icc, not_and_or, not_le] at hy
      show A / 2 < |y|
      have h2 : A < |y + σ * u| := by
        rcases hy with hy | hy
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; exact hy
      have h3 : |y + σ * u| ≤ |y| + σ * |u| := by
        have := abs_add_le y (σ * u); rwa [abs_mul, abs_of_pos hσ] at this
      linarith
  have hm2 : Measurable fun u => ENNReal.ofReal (ρ u) * ENNReal.ofReal (2 * σ / A * |u|) :=
    measurable_ρ.ennreal_ofReal.mul
      (by fun_prop : Measurable fun u : ℝ => 2 * σ / A * |u|).ennreal_ofReal
  calc ∫⁻ u, ENNReal.ofReal (ρ u) * μ ((fun y => y + σ * u) ⁻¹' (Icc (-A) A)ᶜ)
      ≤ ∫⁻ u, (ENNReal.ofReal (ρ u) * μ {x | A / 2 < |x|} +
          ENNReal.ofReal (ρ u) * ENNReal.ofReal (2 * σ / A * |u|)) :=
        lintegral_mono fun u => by rw [← mul_add]; gcongr; exact (hpt u)
    _ = _ := by
        rw [lintegral_add_right _ hm2, lintegral_mul_const _ measurable_ρ.ennreal_ofReal,
          lintegral_ρ, one_mul, lintegral_ρ_abs (2 * σ / A) (by positivity)]
lemma diffP (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (σ : ℝ)
    (hσ : 0 < σ) (A : ℝ) (hA : 0 < A) (s : Set ℝ) (hs : MeasurableSet s) :
    |(∫⁻ x in s, ENNReal.ofReal (fd μ σ x)).toReal -
        (∫⁻ x in s, ENNReal.ofReal (fd ν σ x)).toReal| ≤
      4 / I0 * A * (∫ t in Icc (-(2 / σ)) (2 / σ), ‖charFun μ t - charFun ν t‖) +
        (∫⁻ x in (Icc (-A) A)ᶜ, ENNReal.ofReal (fd μ σ x)).toReal +
        (∫⁻ x in (Icc (-A) A)ᶜ, ENNReal.ofReal (fd ν σ x)).toReal := by
  set I := Icc (-A) A with hIdef
  have hI0 := I0_pos
  set J := ∫ t in Icc (-(2 / σ)) (2 / σ), ‖charFun μ t - charFun ν t‖ with hJ
  have hfin : ∀ (ρ' : Measure ℝ) [IsProbabilityMeasure ρ'] (B : Set ℝ), MeasurableSet B →
      ∫⁻ x in B, ENNReal.ofReal (fd ρ' σ x) ≠ ⊤ := fun ρ' _ B hB =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (P_le_one ρ' σ hσ B hB)
  have hsplit : ∀ (ρ' : Measure ℝ) [IsProbabilityMeasure ρ'],
      (∫⁻ x in s, ENNReal.ofReal (fd ρ' σ x)).toReal =
        (∫ x in s ∩ I, fd ρ' σ x) + (∫⁻ x in s \ I, ENNReal.ofReal (fd ρ' σ x)).toReal := by
    intro ρ' _
    rw [← lintegral_inter_add_sdiff _ s measurableSet_Icc,
      ENNReal.toReal_add (hfin ρ' _ (hs.inter measurableSet_Icc)) (hfin ρ' _ (hs.diff measurableSet_Icc)),
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => fd_nonneg ρ' σ x hσ)
        (fd_cont ρ' σ hσ).aestronglyMeasurable]
  have hint : ∀ (ρ' : Measure ℝ) [IsProbabilityMeasure ρ'], IntegrableOn (fd ρ' σ) (s ∩ I) :=
    fun ρ' _ => ((fd_cont ρ' σ hσ).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      inter_subset_right
  have hpart1 : |(∫ x in s ∩ I, fd μ σ x) - ∫ x in s ∩ I, fd ν σ x| ≤ 4 / I0 * A * J := by
    rw [← integral_sub (hint μ) (hint ν), ← Real.norm_eq_abs]
    have hvol : volume (s ∩ I) < ⊤ :=
      (measure_mono inter_subset_right).trans_lt measure_Icc_lt_top
    have h := norm_setIntegral_le_of_norm_le_const hvol (C := 2 / I0 * J) (f := fun x =>
      fd μ σ x - fd ν σ x) (fun x _ => by rw [Real.norm_eq_abs]; exact fd_diff μ ν σ hσ x)
    have hv : volume.real (s ∩ I) ≤ 2 * A := by
      calc volume.real (s ∩ I) ≤ volume.real I :=
            measureReal_mono inter_subset_right measure_Icc_lt_top.ne
        _ = 2 * A := by rw [hIdef, Real.volume_real_Icc_of_le (by linarith)]; ring
    have hJ0 : 0 ≤ J := setIntegral_nonneg measurableSet_Icc fun t _ => norm_nonneg _
    refine h.trans ?_
    calc 2 / I0 * J * volume.real (s ∩ I) ≤ 2 / I0 * J * (2 * A) := by gcongr
      _ = 4 / I0 * A * J := by ring
  have hpart2 : ∀ (ρ' : Measure ℝ) [IsProbabilityMeasure ρ'],
      0 ≤ (∫⁻ x in s \ I, ENNReal.ofReal (fd ρ' σ x)).toReal ∧
      (∫⁻ x in s \ I, ENNReal.ofReal (fd ρ' σ x)).toReal ≤
        (∫⁻ x in Iᶜ, ENNReal.ofReal (fd ρ' σ x)).toReal := fun ρ' _ =>
    ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono (hfin ρ' _ measurableSet_Icc.compl)
      (lintegral_mono_set fun x hx => hx.2)⟩
  rw [hsplit μ, hsplit ν]
  have a := hpart2 μ; have b := hpart2 ν
  rw [abs_le] at hpart1 ⊢
  constructor <;> linarith [hpart1.1, hpart1.2, a.1, a.2, b.1, b.2]
end BPT_F2S
open BPT_F2S in
theorem solution : ∃ cZ mZ : ℝ, 0 < cZ ∧ 0 < mZ ∧
    ∀ (μ ν : Measure ℝ) (Lip σ A : ℝ), IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      0 < σ → 0 < A →
      (∀ s : ℝ, FoundationsRL.DECLower.tvDist μ (μ.map (· + s)) ≤ Lip * |s|) →
      (∀ s : ℝ, FoundationsRL.DECLower.tvDist ν (ν.map (· + s)) ≤ Lip * |s|) →
      FoundationsRL.DECLower.tvDist μ ν ≤
        2 * Lip * mZ * σ +
          cZ * A * (∫ t in Set.Icc (-(2 / σ)) (2 / σ), ‖charFun μ t - charFun ν t‖) +
          (μ {x | A / 2 < |x|}).toReal + (ν {x | A / 2 < |x|}).toReal + 4 * mZ * σ / A := by
  have hI0 := I0_pos
  have hm0 := mZ0_nonneg
  refine ⟨4 / I0, mZ0 + 1, by positivity, by linarith, ?_⟩
  intro μ ν Lip σ A hμ hν hσ hA hsμ hsν
  have hLip : 0 ≤ Lip := by
    have hmeas : Measurable fun y : ℝ => y + 1 := by fun_prop
    have : IsProbabilityMeasure (μ.map (· + (1:ℝ))) :=
      Measure.isProbabilityMeasure_map hmeas.aemeasurable
    have h := hsμ 1
    have h0 := le_tv μ (μ.map (· + (1:ℝ))) ∅ MeasurableSet.empty
    rw [abs_one, mul_one] at h; linarith [abs_nonneg ((μ ∅).toReal - ((μ.map (· + (1:ℝ))) ∅).toReal)]
  unfold FoundationsRL.DECLower.tvDist
  have : Nonempty {s : Set ℝ // MeasurableSet s} := ⟨⟨∅, MeasurableSet.empty⟩⟩
  refine ciSup_le fun s => ?_
  obtain ⟨s, hs⟩ := s
  have a1 := closeA μ σ hσ Lip hLip hsμ s hs
  have a2 := closeA ν σ hσ Lip hLip hsν s hs
  have b := diffP μ ν σ hσ A hA s hs
  have hc : 0 ≤ 2 * σ / A * mZ0 := by positivity
  have t1 := toReal_le_add _ _ (measure_ne_top _ _) _ hc (tailP μ σ hσ A hA)
  have t2 := toReal_le_add _ _ (measure_ne_top _ _) _ hc (tailP ν σ hσ A hA)
  have hL : 2 * (Lip * σ * mZ0) ≤ 2 * Lip * (mZ0 + 1) * σ := by
    nlinarith [mul_nonneg hLip hσ.le]
  have hT : 2 * (2 * σ / A * mZ0) ≤ 4 * (mZ0 + 1) * σ / A := by
    have h1 : 2 * σ / A * mZ0 ≤ 2 * σ / A * (mZ0 + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : 2 * (2 * σ / A * (mZ0 + 1)) = 4 * (mZ0 + 1) * σ / A := by ring
    linarith
  show |(μ s).toReal - (ν s).toReal| ≤ _
  rw [abs_le] at a1 a2 b ⊢
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, b.1, b.2]
