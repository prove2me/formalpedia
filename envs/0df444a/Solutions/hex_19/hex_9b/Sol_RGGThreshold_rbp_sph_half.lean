-- Prove2me | solution 1 for RGGThreshold.rbp_sph_half
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:29:15.613133+00:00
-- url     : https://prove2.me/submissions/b518b4ea-7199-4d68-9ad8-fdb7ee30573d

import Mathlib
import Definitions.hex_1e.hex_e6.Def_RGGThreshold_routeB
import Theorems.hex_03.hex_1a.Thm_RGGThreshold_rbf_sphCDF_eq
import Theorems.hex_aa.hex_1f.Thm_RGGThreshold_lemma_4_4

open MeasureTheory ProbabilityTheory Set Filter Topology RGGThreshold

namespace RBPhalf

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

lemma mom4 (t : ℝ) :
    ∫ x in Iic t, x ^ 4 * gaussPDF x = 3 * gaussCDF t - (t ^ 3 + 3 * t) * gaussPDF t := by
  have := integral_Iic_of_hasDerivAt_of_tendsto
    (f := fun x => 3 * gaussCDF x - (x ^ 3 + 3 * x) * gaussPDF x)
    (f' := fun x => x ^ 4 * gaussPDF x) (a := t) (m := 0)
    ((((hasDerivAt_cdf t).continuousAt.const_mul 3).sub
      ((((continuous_pow 3).add (continuous_const.mul continuous_id)).mul pdf_cont).continuousAt)).continuousWithinAt)
    (fun x _ => (((hasDerivAt_cdf x).const_mul 3).sub
      (((hd_cube x).add ((hasDerivAt_id' x).const_mul 3)).mul (hasDerivAt_pdf x))).congr_deriv
        (by simp only [Pi.add_apply]; ring))
    ((integrable_pow_pdf 4).integrableOn)
    (by
      have h := (tendsto_cdf_atBot'.const_mul 3).sub
        ((tendsto_pow_pdf_atBot 3).add ((tendsto_pow_pdf_atBot 1).const_mul 3))
      simp only [mul_zero, add_zero, sub_zero] at h
      refine h.congr fun x => ?_
      ring)
  simpa using this

lemma pdf_even (x : ℝ) : gaussPDF (-x) = gaussPDF x := by rw [pdf_eq, pdf_eq, neg_sq]

lemma cdf_neg (z : ℝ) : gaussCDF (-z) = 1 - gaussCDF z := by
  rw [cdf_eq_integral, cdf_eq_integral, ← integral_comp_neg_Ioi]
  simp_rw [pdf_even]
  have h1 := integral_add_compl (s := Iic z) measurableSet_Iic integrable_pdf
  rw [compl_Iic] at h1
  have h2 : ∫ x, gaussPDF x = 1 := integral_gaussianPDFReal_eq_one 0 one_ne_zero
  linarith

lemma meas_firstCoord (k : ℕ) : Measurable (firstCoord : RGGDetect.Sph k → ℝ) := by
  unfold firstCoord
  by_cases h : 0 < k
  · simp only [dif_pos h]
    exact ((continuous_apply _).comp (PiLp.continuous_ofLp 2 _ |>.comp continuous_subtype_val)).measurable
  · simp only [dif_neg h]; exact measurable_const

lemma unif_prob' (m : ℕ) (hm : 1 ≤ m) : IsProbabilityMeasure (RGGDetect.unifSphere m) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    ⟨⟨EuclideanSpace.single (⟨0, hm⟩ : Fin m) (1 : ℝ), 0, by
      intro h
      have := congrArg (fun v : EuclideanSpace ℝ (Fin m) => v ⟨0, hm⟩) h
      simp at this⟩⟩
  unfold RGGDetect.unifSphere
  constructor
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel
    (fun h => (Measure.toSphere_ne_zero (volume : Measure (EuclideanSpace ℝ (Fin m))))
      (Measure.measure_univ_eq_zero.mp h)) (measure_ne_top _ _)


lemma meas_sphPDF (k : ℕ) : Measurable (sphPDF k) := by
  unfold sphPDF
  refine Measurable.ite (measurableSet_lt measurable_id.abs measurable_const) ?_ measurable_const
  fun_prop

lemma psi_nonneg (k : ℕ) (hk : 3 ≤ k) (x : ℝ) : 0 ≤ sphPDF k x := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  unfold sphPDF
  split_ifs with h
  · apply mul_nonneg
    · apply div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
      exact mul_nonneg (Real.sqrt_nonneg _) (Real.Gamma_pos_of_pos (by linarith)).le
    · apply Real.rpow_nonneg
      have hs : Real.sqrt k ^ 2 = k := Real.sq_sqrt (by linarith)
      have hx : x ^ 2 < k := by
        have h2 : |x| ^ 2 < Real.sqrt k ^ 2 := pow_lt_pow_left₀ h (abs_nonneg x) two_ne_zero
        rwa [sq_abs, hs] at h2
      exact sub_nonneg.2 ((div_le_one (by linarith)).2 hx.le)
  · exact le_rfl

lemma C44 : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 3 ≤ k → ∀ t : ℝ,
    |sphPDF k t - gaussPDF t| ≤ C * ((1 + t ^ 4) / k) * gaussPDF t := by
  obtain ⟨C, hC⟩ := lemma_4_4
  refine ⟨|C|, abs_nonneg _, fun k hk t => (hC k hk t).2.trans ?_⟩
  have h0 : 0 ≤ (1 + t ^ 4) / k := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) h0) (pdf_pos t).le

lemma pow_le_poly (k : ℕ) (hk : k ≤ 4) (y : ℝ) : |y| ^ k ≤ 1 + y ^ 4 := by
  have h4 : |y| ^ 4 = y ^ 4 := by
    rw [pow_abs]; exact abs_of_nonneg (by positivity)
  rcases le_total |y| 1 with h | h
  · have := pow_le_one₀ (n := k) (abs_nonneg y) h
    have : 0 ≤ y ^ 4 := by positivity
    linarith
  · have h1 : |y| ^ k ≤ |y| ^ 4 := pow_le_pow_right₀ h hk
    linarith

lemma dom (k : ℕ) (hk : k ≤ 4) (y : ℝ) : (1 + y ^ 4) * |y| ^ k ≤ 2 + 2 * y ^ 8 := by
  have h := pow_le_poly k hk y
  have h0 : 0 ≤ 1 + y ^ 4 := by positivity
  have e : y ^ 8 = (y ^ 4) ^ 2 := by ring
  rw [e]
  nlinarith [sq_nonneg (y ^ 4 - 1), mul_le_mul_of_nonneg_left h h0]

noncomputable def G (y : ℝ) : ℝ := 2 * gaussPDF y + 2 * (y ^ 8 * gaussPDF y)

lemma integrable_G : Integrable G :=
  (integrable_pdf.const_mul 2).add ((integrable_pow_pdf 8).const_mul 2)

lemma G_nonneg (y : ℝ) : 0 ≤ G y := by
  have := pdf_pos y
  unfold G; positivity

lemma integrable_psi_pow (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ k : ℕ, 3 ≤ k → ∀ t : ℝ,
    |sphPDF k t - gaussPDF t| ≤ C * ((1 + t ^ 4) / k) * gaussPDF t)
    (m : ℕ) (hm : 3 ≤ m) (k : ℕ) (hk : k ≤ 4) :
    Integrable (fun y => y ^ k * sphPDF m y) := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  refine Integrable.mono' (integrable_G.const_mul (1 + C))
    (((continuous_pow k).measurable.mul (meas_sphPDF m)).aestronglyMeasurable)
    (Eventually.of_forall fun y => ?_)
  have h1 := hC m hm y
  have h2 := dom k hk y
  have hφ := pdf_pos y
  have hψ := psi_nonneg m hm y
  have hd : (1 + y ^ 4) / m ≤ 1 + y ^ 4 := div_le_self (by positivity) (by linarith)
  have hψb : sphPDF m y ≤ (1 + C) * (1 + y ^ 4) * gaussPDF y := by
    have := (le_abs_self _).trans h1
    have h3 : C * ((1 + y ^ 4) / m) * gaussPDF y ≤ C * (1 + y ^ 4) * gaussPDF y :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hC0) hφ.le
    have h4 : gaussPDF y ≤ (1 + y ^ 4) * gaussPDF y := by
      have : 0 ≤ y ^ 4 := by positivity
      nlinarith
    nlinarith
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hψ]
  calc |y| ^ k * sphPDF m y ≤ |y| ^ k * ((1 + C) * (1 + y ^ 4) * gaussPDF y) :=
        mul_le_mul_of_nonneg_left hψb (by positivity)
    _ = (1 + C) * (((1 + y ^ 4) * |y| ^ k) * gaussPDF y) := by ring
    _ ≤ (1 + C) * ((2 + 2 * y ^ 8) * gaussPDF y) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hφ.le) (by linarith)
    _ = (1 + C) * G y := by unfold G; ring

lemma cmp (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ k : ℕ, 3 ≤ k → ∀ t : ℝ,
    |sphPDF k t - gaussPDF t| ≤ C * ((1 + t ^ 4) / k) * gaussPDF t)
    (m : ℕ) (hm : 3 ≤ m) (k : ℕ) (hk : k ≤ 4) (S : Set ℝ) (hS : MeasurableSet S) :
    |(∫ y in S, y ^ k * sphPDF m y) - ∫ y in S, y ^ k * gaussPDF y| ≤ C / m * ∫ y, G y := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hsub : (∫ y in S, y ^ k * sphPDF m y) - ∫ y in S, y ^ k * gaussPDF y =
      ∫ y in S, (y ^ k * sphPDF m y - y ^ k * gaussPDF y) :=
    (integral_sub ((integrable_psi_pow C hC0 hC m hm k hk).integrableOn (s := S))
      ((integrable_pow_pdf k).integrableOn (s := S))).symm
  rw [hsub, ← integral_const_mul]
  have hb : ∀ y, ‖y ^ k * sphPDF m y - y ^ k * gaussPDF y‖ ≤ C / m * G y := by
    intro y
    have h1 := hC m hm y
    have h2 := dom k hk y
    have hφ := pdf_pos y
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_pow]
    calc |y| ^ k * |sphPDF m y - gaussPDF y| ≤ |y| ^ k * (C * ((1 + y ^ 4) / m) * gaussPDF y) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = C / m * (((1 + y ^ 4) * |y| ^ k) * gaussPDF y) := by ring
      _ ≤ C / m * ((2 + 2 * y ^ 8) * gaussPDF y) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hφ.le) (by positivity)
      _ = C / m * G y := by unfold G; ring
  calc _ ≤ ∫ y in S, C / m * G y :=
        norm_integral_le_of_norm_le ((integrable_G.const_mul _).integrableOn)
          (Eventually.of_forall hb)
    _ ≤ ∫ y, C / m * G y :=
        setIntegral_le_integral (integrable_G.const_mul _)
          (Eventually.of_forall fun y => mul_nonneg (by positivity) (G_nonneg y))

lemma map_eq (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ k : ℕ, 3 ≤ k → ∀ t : ℝ,
    |sphPDF k t - gaussPDF t| ≤ C * ((1 + t ^ 4) / k) * gaussPDF t)
    (m : ℕ) (hm : 3 ≤ m) :
    (sphMarg m).map (fun x => Real.sqrt m * x) =
      volume.withDensity (fun y => ENNReal.ofReal (sphPDF m y)) := by
  have hi : Integrable (sphPDF m) := by
    have := integrable_psi_pow C hC0 hC m hm 0 (by norm_num)
    simpa using this
  refine Measure.ext_of_Iic _ _ (fun a => ?_)
  rw [Measure.map_apply (measurable_const_mul _) measurableSet_Iic,
    withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn
      (Eventually.of_forall fun y => psi_nonneg m hm y),
    ← rbf_sphCDF_eq m hm a]
  unfold sphMarg sphCDF
  rw [Measure.map_apply (meas_firstCoord m) ((measurable_const_mul _) measurableSet_Iic),
    measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rfl

lemma setInt_cv (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ k : ℕ, 3 ≤ k → ∀ t : ℝ,
    |sphPDF k t - gaussPDF t| ≤ C * ((1 + t ^ 4) / k) * gaussPDF t)
    (m : ℕ) (hm : 3 ≤ m) (S : Set ℝ) (hS : MeasurableSet S) (f : ℝ → ℝ) (hf : Measurable f) :
    ∫ x in (fun x => Real.sqrt m * x) ⁻¹' S, f (Real.sqrt m * x) ∂(sphMarg m) =
      ∫ y in S, f y * sphPDF m y := by
  rw [← setIntegral_map hS hf.aestronglyMeasurable (measurable_const_mul _).aemeasurable,
    map_eq C hC0 hC m hm,
    setIntegral_withDensity_eq_setIntegral_toReal_smul (f := fun y => ENNReal.ofReal (sphPDF m y))
      (ENNReal.measurable_ofReal.comp (meas_sphPDF m))
      (Eventually.of_forall fun y => ENNReal.ofReal_lt_top) _ hS]
  refine setIntegral_congr_fun hS (fun y _ => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (psi_nonneg m hm y), mul_comm]

lemma sph_mom (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ k : ℕ, 3 ≤ k → ∀ t : ℝ,
    |sphPDF k t - gaussPDF t| ≤ C * ((1 + t ^ 4) / k) * gaussPDF t)
    (m : ℕ) (hm : 3 ≤ m) (k : ℕ) (hk : k ≤ 4) (S S' : Set ℝ) (hS : MeasurableSet S)
    (hpre : (fun x => Real.sqrt m * x) ⁻¹' S = S') :
    |(∫ x in S', x ^ k ∂(sphMarg m)) - (∫ y in S, y ^ k * gaussPDF y) / Real.sqrt m ^ k| ≤
      C / m * (∫ y, G y) / Real.sqrt m ^ k := by
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < m by omega))
  have e1 : ∫ x in S', x ^ k ∂(sphMarg m) = (∫ y in S, y ^ k * sphPDF m y) / Real.sqrt m ^ k := by
    rw [← hpre]
    have h := setInt_cv C hC0 hC m hm S hS (fun y => (y / Real.sqrt m) ^ k) (by fun_prop)
    have e : ∀ x : ℝ, (Real.sqrt m * x / Real.sqrt m) ^ k = x ^ k := by
      intro x; rw [mul_div_cancel_left₀ _ hs.ne']
    have h' : ∫ x in (fun x => Real.sqrt m * x) ⁻¹' S, x ^ k ∂(sphMarg m) =
        ∫ x in (fun x => Real.sqrt m * x) ⁻¹' S, (Real.sqrt m * x / Real.sqrt m) ^ k ∂(sphMarg m) := by
      simp only [e]
    rw [h', h, ← integral_div]
    refine setIntegral_congr_fun hS (fun y _ => ?_)
    rw [div_pow]; ring
  rw [e1, ← sub_div, abs_div, abs_of_pos (pow_pos hs k)]
  exact div_le_div_of_nonneg_right (cmp C hC0 hC m hm k hk S hS) (pow_pos hs k).le

lemma gIci (k : ℕ) (T : ℝ) :
    ∫ y in Ici T, y ^ k * gaussPDF y = (-1) ^ k * ∫ z in Iic (-T), z ^ k * gaussPDF z := by
  rw [integral_Ici_eq_integral_Ioi, ← integral_comp_neg_Ioi, ← integral_const_mul]
  congr 1; funext y
  rw [pdf_even, neg_pow y k]
  have h1 : (-1 : ℝ) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  linear_combination (-(y ^ k * gaussPDF y)) * h1

lemma pre_Ici (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) :
    (fun x => Real.sqrt m * x) ⁻¹' Ici (Real.sqrt m * θ) = Ici θ := by
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < m by omega))
  ext x; simp only [mem_preimage, mem_Ici]; exact mul_le_mul_iff_right₀ hs

lemma pre_Iio (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) :
    (fun x => Real.sqrt m * x) ⁻¹' Iio (Real.sqrt m * θ) = Iio θ := by
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < m by omega))
  ext x; simp only [mem_preimage, mem_Iio]; exact mul_lt_mul_iff_right₀ hs

lemma real_eq (m : ℕ) (S : Set ℝ) : (sphMarg m).real S = ∫ x in S, x ^ 0 ∂(sphMarg m) := by
  simp

end RBPhalf

open RBPhalf in
theorem solution : ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 3 ≤ m → ∀ θ T : ℝ, T = Real.sqrt m * θ →
    |(sphMarg m).real (Set.Ici θ) - gaussCDF (-T)| ≤ C / m ∧
    |(∫ x in Set.Ici θ, x ∂(sphMarg m)) - gaussPDF T / Real.sqrt m| ≤ C / (m * Real.sqrt m) ∧
    |(∫ x in Set.Ici θ, x ^ 2 ∂(sphMarg m)) - (gaussCDF (-T) + T * gaussPDF T) / m| ≤ C / m ^ 2 ∧
    |(∫ x in Set.Ici θ, x ^ 4 ∂(sphMarg m)) -
        (3 * gaussCDF (-T) + (T ^ 3 + 3 * T) * gaussPDF T) / m ^ 2| ≤ C / m ^ 3 ∧
    |(sphMarg m).real (Set.Iio θ) - gaussCDF T| ≤ C / m ∧
    |(∫ x in Set.Iio θ, x ∂(sphMarg m)) + gaussPDF T / Real.sqrt m| ≤ C / (m * Real.sqrt m) ∧
    |(∫ x in Set.Iio θ, x ^ 2 ∂(sphMarg m)) - (gaussCDF T - T * gaussPDF T) / m| ≤ C / m ^ 2 ∧
    |(∫ x in Set.Iio θ, x ^ 4 ∂(sphMarg m)) -
        (3 * gaussCDF T - (T ^ 3 + 3 * T) * gaussPDF T) / m ^ 2| ≤ C / m ^ 3 := by
  obtain ⟨C0, hC0, hC⟩ := C44
  have hMG : 0 ≤ ∫ y, G y := integral_nonneg G_nonneg
  refine ⟨C0 * (∫ y, G y) + 1, by positivity, fun m hm θ T hT => ?_⟩
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < m by omega))
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have s2 : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm0.le
  have s4 : Real.sqrt m ^ 4 = (m : ℝ) ^ 2 := by rw [show 4 = 2 * 2 by rfl, pow_mul, s2]
  set K := C0 * (∫ y, G y) with hK
  have hK0 : 0 ≤ K := by positivity
  have hpi : (fun x => Real.sqrt m * x) ⁻¹' Ici T = Ici θ := by rw [hT]; exact pre_Ici m (by omega) θ
  have hpo : (fun x => Real.sqrt m * x) ⁻¹' Iio T = Iio θ := by rw [hT]; exact pre_Iio m (by omega) θ
  have mI := fun k (hk : k ≤ 4) => sph_mom C0 hC0 hC m hm k hk (Ici T) (Ici θ) measurableSet_Ici hpi
  have mO := fun k (hk : k ≤ 4) => sph_mom C0 hC0 hC m hm k hk (Iio T) (Iio θ) measurableSet_Iio hpo
  have g0 : ∫ y in Ici T, y ^ 0 * gaussPDF y = gaussCDF (-T) := by
    rw [gIci, cdf_eq_integral]; simp
  have g1 : ∫ y in Ici T, y ^ 1 * gaussPDF y = gaussPDF T := by
    rw [gIci]; simp only [pow_one]; rw [mom1, pdf_even]; ring
  have g2 : ∫ y in Ici T, y ^ 2 * gaussPDF y = gaussCDF (-T) + T * gaussPDF T := by
    rw [gIci, mom2, pdf_even]; ring
  have g4 : ∫ y in Ici T, y ^ 4 * gaussPDF y = 3 * gaussCDF (-T) + (T ^ 3 + 3 * T) * gaussPDF T := by
    rw [gIci, mom4, pdf_even]; ring
  have o0 : ∫ y in Iio T, y ^ 0 * gaussPDF y = gaussCDF T := by
    rw [← integral_Iic_eq_integral_Iio, cdf_eq_integral]; simp
  have o1 : ∫ y in Iio T, y ^ 1 * gaussPDF y = -gaussPDF T := by
    rw [← integral_Iic_eq_integral_Iio]; simp only [pow_one]; rw [mom1]
  have o2 : ∫ y in Iio T, y ^ 2 * gaussPDF y = gaussCDF T - T * gaussPDF T := by
    rw [← integral_Iic_eq_integral_Iio, mom2]
  have o4 : ∫ y in Iio T, y ^ 4 * gaussPDF y = 3 * gaussCDF T - (T ^ 3 + 3 * T) * gaussPDF T := by
    rw [← integral_Iic_eq_integral_Iio, mom4]
  have b0 : K / m ≤ (K + 1) / m := div_le_div_of_nonneg_right (by linarith) hm0.le
  have b1 : K / m / Real.sqrt m ^ 1 ≤ (K + 1) / (m * Real.sqrt m) := by
    rw [pow_one, div_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have b2 : K / m / Real.sqrt m ^ 2 ≤ (K + 1) / m ^ 2 := by
    rw [s2, div_div, ← sq]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have b4 : K / m / Real.sqrt m ^ 4 ≤ (K + 1) / m ^ 3 := by
    rw [s4, div_div, ← pow_succ']; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have r0 := mI 0 (by norm_num); have r1 := mI 1 (by norm_num)
  have r2 := mI 2 (by norm_num); have r4 := mI 4 (by norm_num)
  have q0 := mO 0 (by norm_num); have q1 := mO 1 (by norm_num)
  have q2 := mO 2 (by norm_num); have q4 := mO 4 (by norm_num)
  rw [g0, pow_zero, div_one, div_one, ← real_eq] at r0
  rw [g1, pow_one] at r1; simp only [pow_one] at r1
  rw [g2, s2] at r2; rw [g4, s4] at r4
  rw [o0, pow_zero, div_one, div_one, ← real_eq] at q0
  rw [o1, pow_one] at q1; simp only [pow_one] at q1
  rw [o2, s2] at q2; rw [o4, s4] at q4
  rw [s2] at b2; rw [s4] at b4; rw [pow_one] at b1
  have eK : C0 / m * ∫ y, G y = K / m := by rw [hK]; ring
  rw [eK] at r0 r1 r2 r4 q0 q1 q2 q4
  refine ⟨r0.trans b0, r1.trans b1, r2.trans b2, r4.trans b4, q0.trans b0, ?_, q2.trans b2, q4.trans b4⟩
  rw [neg_div, sub_neg_eq_add] at q1
  exact q1.trans b1
