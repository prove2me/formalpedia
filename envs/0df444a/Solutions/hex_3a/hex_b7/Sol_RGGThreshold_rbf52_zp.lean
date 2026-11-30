-- Prove2me | solution 1 for RGGThreshold.rbf52_zp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:44:31.898238+00:00
-- url     : https://prove2.me/submissions/e3ec2cae-ffa9-40e8-b3dd-93d2dedbd667

import Mathlib
import Definitions.hex_e4.hex_a9.Def_RGGThreshold_gaussCDF



open MeasureTheory ProbabilityTheory Set Filter Topology RGGThreshold

namespace RBF52zp

lemma pdf_eq (x : ℝ) : gaussPDF x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  simp [gaussPDF, gaussianPDFReal_def]

lemma pdf_pos (x : ℝ) : 0 < gaussPDF x := gaussianPDFReal_pos _ _ _ one_ne_zero

lemma pdf_cont : Continuous gaussPDF := by
  have : gaussPDF = fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := funext pdf_eq
  rw [this]; fun_prop

lemma hasDerivAt_pdf (x : ℝ) : HasDerivAt gaussPDF (-x * gaussPDF x) x := by
  have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-x) x :=
    (((hasDerivAt_pow 2 x).neg).div_const 2).congr_deriv (by norm_num; ring)
  have h2 := (h1.exp).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  rw [pdf_eq]
  have e : gaussPDF = fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := funext pdf_eq
  rw [e]
  exact h2.congr_deriv (by ring)

lemma integrable_pow_pdf (k : ℕ) : Integrable (fun x => x ^ k * gaussPDF x) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := (k : ℝ))
    (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)
  have h2 := h.const_mul (Real.sqrt (2 * Real.pi))⁻¹
  refine h2.congr (Eventually.of_forall fun x => ?_)
  simp only
  rw [pdf_eq, Real.rpow_natCast, show (-(1 / 2 : ℝ)) * x ^ 2 = -x ^ 2 / 2 by ring]
  ring

lemma integrable_pdf : Integrable gaussPDF :=
  (integrable_pow_pdf 0).congr (Eventually.of_forall fun x => by simp)

lemma hd_sq (x : ℝ) : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
  simpa using hasDerivAt_pow 2 x

lemma hd_cube (x : ℝ) : HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x := by
  simpa using hasDerivAt_pow 3 x

lemma cdf_eq_integral (t : ℝ) : gaussCDF t = ∫ x in Iic t, gaussPDF x := by
  rw [gaussCDF, cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal]
  · rfl
  · exact setIntegral_nonneg measurableSet_Iic fun x _ => (pdf_pos x).le

lemma hasDerivAt_cdf (t : ℝ) : HasDerivAt gaussCDF (gaussPDF t) t := by
  have hfun : gaussCDF = fun x => gaussCDF 0 + ∫ y in (0 : ℝ)..x, gaussPDF y := by
    funext x
    rw [← intervalIntegral.integral_Iic_sub_Iic integrable_pdf.integrableOn
      integrable_pdf.integrableOn, cdf_eq_integral, cdf_eq_integral]
    ring
  rw [hfun]
  exact ((pdf_cont.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add _

lemma cdf_pos (t : ℝ) : 0 < gaussCDF t := by
  rw [cdf_eq_integral, integral_pos_iff_support_of_nonneg (fun x => (pdf_pos x).le)
    integrable_pdf.integrableOn]
  have : Function.support gaussPDF = univ := by
    ext x; simp [(pdf_pos x).ne']
  rw [this, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Iic]
  exact ENNReal.zero_lt_top

lemma cdf_le_one' (t : ℝ) : gaussCDF t ≤ 1 := cdf_le_one _ _

lemma tendsto_pow_exp_atBot (k : ℕ) :
    Tendsto (fun x : ℝ => x ^ k * Real.exp (-x ^ 2 / 2)) atBot (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => |x| ^ k * Real.exp (-|x|)) atBot (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp tendsto_abs_atBot_atTop
  have h2 : Tendsto (fun x : ℝ => Real.exp (1 / 2) * (|x| ^ k * Real.exp (-|x|))) atBot (𝓝 0) := by
    simpa using h1.const_mul (Real.exp (1 / 2))
  refine squeeze_zero_norm (fun x => ?_) h2
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  have : Real.exp (-x ^ 2 / 2) ≤ Real.exp (1 / 2) * Real.exp (-|x|) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.2
    have : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    nlinarith [sq_nonneg (|x| - 1)]
  calc |x| ^ k * Real.exp (-x ^ 2 / 2) ≤ |x| ^ k * (Real.exp (1 / 2) * Real.exp (-|x|)) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

lemma tendsto_pow_pdf_atBot (k : ℕ) :
    Tendsto (fun x : ℝ => x ^ k * gaussPDF x) atBot (𝓝 0) := by
  have := (tendsto_pow_exp_atBot k).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  simp only [mul_zero] at this
  refine this.congr fun x => ?_
  rw [pdf_eq]; ring

lemma tendsto_pdf_atBot : Tendsto gaussPDF atBot (𝓝 0) := by
  simpa using tendsto_pow_pdf_atBot 0

lemma tendsto_cdf_atBot' : Tendsto gaussCDF atBot (𝓝 0) := tendsto_cdf_atBot _

lemma mom1 (t : ℝ) : ∫ x in Iic t, x * gaussPDF x = -gaussPDF t := by
  have := integral_Iic_of_hasDerivAt_of_tendsto (f := fun x => -gaussPDF x)
    (f' := fun x => x * gaussPDF x) (a := t) (m := 0)
    (pdf_cont.neg.continuousAt.continuousWithinAt)
    (fun x _ => ((hasDerivAt_pdf x).neg).congr_deriv (by ring))
    (by simpa using (integrable_pow_pdf 1).integrableOn)
    (by simpa using tendsto_pdf_atBot.neg)
  simpa using this

lemma mom2 (t : ℝ) : ∫ x in Iic t, x ^ 2 * gaussPDF x = gaussCDF t - t * gaussPDF t := by
  have := integral_Iic_of_hasDerivAt_of_tendsto (f := fun x => gaussCDF x - x * gaussPDF x)
    (f' := fun x => x ^ 2 * gaussPDF x) (a := t) (m := 0)
    (((hasDerivAt_cdf t).continuousAt.sub (continuous_id.mul pdf_cont).continuousAt).continuousWithinAt)
    (fun x _ => ((hasDerivAt_cdf x).sub ((hasDerivAt_id' x).mul (hasDerivAt_pdf x))).congr_deriv
      (by ring))
    ((integrable_pow_pdf 2).integrableOn)
    (by
      have := tendsto_cdf_atBot'.sub (by simpa using tendsto_pow_pdf_atBot 1)
      simpa using this)
  simpa using this

lemma mom3 (t : ℝ) : ∫ x in Iic t, x ^ 3 * gaussPDF x = -((t ^ 2 + 2) * gaussPDF t) := by
  have := integral_Iic_of_hasDerivAt_of_tendsto (f := fun x => -((x ^ 2 + 2) * gaussPDF x))
    (f' := fun x => x ^ 3 * gaussPDF x) (a := t) (m := 0)
    ((((continuous_pow 2).add continuous_const).mul pdf_cont).neg.continuousAt.continuousWithinAt)
    (fun x _ => ((((hd_sq x).add_const 2).mul (hasDerivAt_pdf x)).neg).congr_deriv (by ring))
    ((integrable_pow_pdf 3).integrableOn)
    (by
      have h := ((tendsto_pow_pdf_atBot 2).add ((tendsto_pdf_atBot).const_mul 2)).neg
      simp only [add_zero, mul_zero, neg_zero] at h
      refine h.congr fun x => ?_
      ring)
  simpa using this

lemma int_comb (t c0 c1 c2 c3 : ℝ) :
    ∫ x in Iic t, (c0 * gaussPDF x + c1 * (x * gaussPDF x) + c2 * (x ^ 2 * gaussPDF x) +
      c3 * (x ^ 3 * gaussPDF x)) =
    c0 * gaussCDF t + c1 * (-gaussPDF t) + c2 * (gaussCDF t - t * gaussPDF t) +
      c3 * (-((t ^ 2 + 2) * gaussPDF t)) := by
  have i0 := (integrable_pdf.integrableOn (s := Iic t)).const_mul c0
  have i1 := ((integrable_pow_pdf 1).integrableOn (s := Iic t)).const_mul c1
  have i2 := ((integrable_pow_pdf 2).integrableOn (s := Iic t)).const_mul c2
  have i3 := ((integrable_pow_pdf 3).integrableOn (s := Iic t)).const_mul c3
  simp only [pow_one] at i1
  rw [integral_add (f := fun x => c0 * gaussPDF x + c1 * (x * gaussPDF x) + c2 * (x ^ 2 * gaussPDF x))
      (g := fun x => c3 * (x ^ 3 * gaussPDF x)) ((i0.add i1).add i2) i3,
    integral_add (f := fun x => c0 * gaussPDF x + c1 * (x * gaussPDF x))
      (g := fun x => c2 * (x ^ 2 * gaussPDF x)) (i0.add i1) i2,
    integral_add (f := fun x => c0 * gaussPDF x) (g := fun x => c1 * (x * gaussPDF x)) i0 i1,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    ← cdf_eq_integral, mom1, mom2, mom3]

lemma int_nonneg_poly (t : ℝ) (g : ℝ → ℝ) (c0 c1 c2 c3 : ℝ)
    (hg : ∀ x, g x = c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3) (hpos : ∀ x ≤ t, 0 ≤ g x) :
    0 ≤ c0 * gaussCDF t + c1 * (-gaussPDF t) + c2 * (gaussCDF t - t * gaussPDF t) +
      c3 * (-((t ^ 2 + 2) * gaussPDF t)) := by
  rw [← int_comb]
  apply setIntegral_nonneg measurableSet_Iic
  intro x hx
  have := mul_nonneg (hpos x hx) (pdf_pos x).le
  rw [hg] at this
  linarith [this]

/-- `t Φ(t) + φ(t) ≥ 0`. -/
lemma w_aux (t : ℝ) : 0 ≤ t * gaussCDF t + gaussPDF t := by
  have := int_nonneg_poly t (fun x => t - x) t (-1) 0 0 (fun x => by ring)
    (fun x hx => by show 0 ≤ t - x; linarith)
  linarith

/-- variance of the truncated normal is nonnegative -/
lemma var_aux (t : ℝ) (m : ℝ) :
    0 ≤ m ^ 2 * gaussCDF t + 2 * m * (-gaussPDF t) + (gaussCDF t - t * gaussPDF t) := by
  have := int_nonneg_poly t (fun x => (x + m) ^ 2) (m ^ 2) (2 * m) 1 0 (fun x => by ring)
    (fun x _ => sq_nonneg _)
  linarith

lemma mills_aux (t : ℝ) : 0 ≤ (t ^ 3 + 3 * t) * gaussCDF t + (t ^ 2 + 2) * gaussPDF t := by
  have := int_nonneg_poly t (fun x => (t - x) ^ 3) (t ^ 3) (-3 * t ^ 2) (3 * t) (-1)
    (fun x => by ring) (fun x hx => by show 0 ≤ (t - x) ^ 3; exact pow_nonneg (by linarith) 3)
  linarith

lemma lam_def (t : ℝ) : millsLam t = gaussPDF t / gaussCDF t := rfl

lemma lam_pos (t : ℝ) : 0 < millsLam t := div_pos (pdf_pos t) (cdf_pos t)

lemma w_nonneg (t : ℝ) : 0 ≤ t + millsLam t := by
  have h := w_aux t
  have hc := cdf_pos t
  rw [lam_def]
  have : t + gaussPDF t / gaussCDF t = (t * gaussCDF t + gaussPDF t) / gaussCDF t := by
    field_simp
  rw [this]; positivity

lemma uw_le_one (t : ℝ) : millsLam t * (t + millsLam t) ≤ 1 := by
  have hc := cdf_pos t
  have h := var_aux t (millsLam t)
  rw [lam_def] at h ⊢
  set Φ := gaussCDF t; set φ := gaussPDF t
  have key : φ / Φ * (t + φ / Φ) = (t * φ * Φ + φ ^ 2) / Φ ^ 2 := by field_simp
  rw [key, div_le_one (by positivity)]
  have h2 : (φ / Φ) ^ 2 * Φ = φ ^ 2 / Φ := by field_simp
  have h3 : 2 * (φ / Φ) * (-φ) = -(2 * (φ ^ 2 / Φ)) := by ring
  rw [h2, h3] at h
  have h4 : 0 ≤ (Φ - t * φ - φ ^ 2 / Φ) * Φ := mul_nonneg (by linarith) hc.le
  have h5 : (Φ - t * φ - φ ^ 2 / Φ) * Φ = Φ ^ 2 - t * φ * Φ - φ ^ 2 := by field_simp
  nlinarith


lemma cont_cdf : Continuous gaussCDF :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_cdf t).continuousAt

lemma pdf_even (x : ℝ) : gaussPDF (-x) = gaussPDF x := by rw [pdf_eq, pdf_eq, neg_sq]

lemma cdf_neg (z : ℝ) : gaussCDF (-z) = 1 - gaussCDF z := by
  rw [cdf_eq_integral, cdf_eq_integral, ← integral_comp_neg_Ioi]
  simp_rw [pdf_even]
  have h1 := integral_add_compl (s := Iic z) measurableSet_Iic integrable_pdf
  rw [compl_Iic] at h1
  have h2 : ∫ x, gaussPDF x = 1 := integral_gaussianPDFReal_eq_one 0 one_ne_zero
  linarith

lemma zp_spec (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) : gaussCDF (zp p) = 1 - p := by
  set S := {z : ℝ | 1 - p ≤ gaussCDF z} with hS
  have hne : S.Nonempty := by
    have := (tendsto_cdf_atTop (gaussianReal 0 1)).eventually (lt_mem_nhds (show 1 - p < 1 by linarith))
    obtain ⟨z, hz⟩ := this.exists
    exact ⟨z, hz.le⟩
  have hbdd : BddBelow S := by
    have := tendsto_cdf_atBot'.eventually (gt_mem_nhds (show (0 : ℝ) < 1 - p by linarith))
    obtain ⟨b, hb⟩ := Filter.eventually_atBot.1 this
    refine ⟨b, fun z hz => ?_⟩
    by_contra h; push Not at h
    have := hb z h.le
    exact absurd hz (not_le.2 this)
  have hcl : IsClosed S := isClosed_le continuous_const cont_cdf
  have hmem : zp p ∈ S := hcl.csInf_mem hne hbdd
  apply le_antisymm _ hmem
  have hlt : ∀ z < zp p, gaussCDF z ≤ 1 - p := by
    intro z hz
    by_contra h; push Not at h
    have : zp p ≤ z := csInf_le hbdd h.le
    linarith
  have hT : Tendsto gaussCDF (𝓝[<] zp p) (𝓝 (gaussCDF (zp p))) :=
    cont_cdf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto hT (eventually_nhdsWithin_of_forall fun z (hz : z ∈ Iio (zp p)) => hlt z hz)

lemma zp_neg (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) : gaussCDF (-zp p) = p := by
  rw [cdf_neg, zp_spec p hp0 hp1]; ring

lemma cdf_zero : gaussCDF 0 = 1 / 2 := by
  have := cdf_neg 0; rw [neg_zero] at this; linarith

lemma zp_nonneg (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1 / 2) : 0 ≤ zp p := by
  by_contra h; push Not at h
  have := monotone_cdf (gaussianReal 0 1) h.le
  have e := zp_spec p hp0 (by linarith)
  change gaussCDF (zp p) ≤ gaussCDF 0 at this
  rw [e, cdf_zero] at this; linarith

lemma pdf_le_exp (z : ℝ) : gaussPDF z ≤ Real.exp (-z ^ 2 / 2) := by
  rw [pdf_eq]
  have hs : 1 ≤ Real.sqrt (2 * Real.pi) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith [Real.pi_gt_three]
  have : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
  nlinarith [Real.exp_pos (-z ^ 2 / 2)]

lemma tail_le (c : ℝ) (hc : 1 ≤ c) : gaussCDF (-c) ≤ Real.exp (-c ^ 2 / 2) := by
  have h1 := w_nonneg (-c)
  have hc0 := cdf_pos (-c)
  simp only [lam_def, pdf_even] at h1
  have h2 : c * gaussCDF (-c) ≤ gaussPDF c := by
    have : c ≤ gaussPDF c / gaussCDF (-c) := by linarith
    rwa [le_div_iff₀ hc0] at this
  have := pdf_le_exp c
  nlinarith


lemma cdf_quarter : gaussCDF (1 / 4) ≤ 5 / 8 := by
  have h0 := cdf_zero
  have hs : 2 ≤ Real.sqrt (2 * Real.pi) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith [Real.pi_gt_three]
  have hφ : ∀ x, gaussPDF x ≤ 1 / 2 := by
    intro x
    rw [pdf_eq]
    have h1 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
    have h2 : Real.exp (-x ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg x])
    calc _ ≤ 1 / 2 * 1 := mul_le_mul h1 h2 (Real.exp_pos _).le (by norm_num)
      _ = 1 / 2 := by ring
  have hdiff : gaussCDF (1 / 4) - gaussCDF 0 = ∫ x in (0 : ℝ)..(1 / 4), gaussPDF x := by
    rw [cdf_eq_integral, cdf_eq_integral, intervalIntegral.integral_Iic_sub_Iic
      integrable_pdf.integrableOn integrable_pdf.integrableOn]
  have := intervalIntegral.integral_mono_on (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    integrable_pdf.intervalIntegrable (intervalIntegrable_const (c := (1 / 2 : ℝ)))
    (fun x _ => hφ x)
  rw [intervalIntegral.integral_const, smul_eq_mul] at this
  linarith

end RBF52zp

open RBF52zp in
theorem solution (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1 / 3) :
    1 / 4 ≤ RGGThreshold.zp p ∧ RGGThreshold.zp p ≤ 1 + Real.sqrt (2 * Real.log (1 / p)) ∧
    RGGThreshold.aCoef p ≤ (RGGThreshold.zp p + 1) * p ∧
    RGGThreshold.millsLam (-RGGThreshold.zp p) = RGGThreshold.aCoef p / p ∧
    RGGThreshold.millsLam (RGGThreshold.zp p) = RGGThreshold.aCoef p / (1 - p) := by
  set z := RGGThreshold.zp p with hz
  have hspec : gaussCDF z = 1 - p := zp_spec p hp0 (by linarith)
  have hneg : gaussCDF (-z) = p := zp_neg p hp0 (by linarith)
  have hz0 : 0 ≤ z := zp_nonneg p hp0 (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_contra h; push Not at h
    have := monotone_cdf (gaussianReal 0 1) h.le
    change gaussCDF z ≤ gaussCDF (1 / 4) at this
    have := cdf_quarter
    linarith
  · rcases lt_or_ge z 1 with h | h
    · linarith [Real.sqrt_nonneg (2 * Real.log (1 / p))]
    · have ht := tail_le z h
      rw [hneg] at ht
      have h5 : Real.log p ≤ -z ^ 2 / 2 := by
        rw [← Real.exp_le_exp, Real.exp_log hp0]; exact ht
      have hLp : Real.log (1 / p) = -Real.log p := by rw [one_div, Real.log_inv]
      have h6 : z ^ 2 ≤ 2 * Real.log (1 / p) := by rw [hLp]; linarith
      have : z ≤ Real.sqrt (2 * Real.log (1 / p)) := by
        calc z = Real.sqrt (z ^ 2) := (Real.sqrt_sq hz0).symm
          _ ≤ _ := Real.sqrt_le_sqrt h6
      linarith
  · have hu := uw_le_one (-z)
    rw [lam_def, pdf_even, hneg] at hu
    have hl0 : 0 < gaussPDF z / p := div_pos (pdf_pos z) hp0
    have hlam : gaussPDF z / p ≤ z + 1 := by
      by_contra h; push Not at h
      nlinarith
    rw [div_le_iff₀ hp0] at hlam
    show gaussPDF z ≤ (z + 1) * p
    linarith
  · rw [lam_def, pdf_even, hneg]; rfl
  · rw [lam_def, hspec]; rfl
