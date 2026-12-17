-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Gap48.P07.cesaro_bernstein_norm
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-16T23:56:35.628386+00:00
-- url     : https://prove2.me/submissions/110a6f75-6c6f-4891-a910-de28bc058538

import Definitions.hex_a4.hex_d2.Def_QAlgorithms_Papers_Independent_Gap48_P07
import Theorems.hex_b2.hex_5a.Thm_Kyprianou_Ch08_StageB_p2m81_finite_measure_eq_of_positive_laplace_eq_public

-- Portions adapted from bhiaibogf, Prove2Me submission 4c381f37-09c6-494e-ae87-6eddc8e53e4c (Apache-2.0).
-- Portions adapted from bhiaibogf, Prove2Me submission 52170e66-9100-4434-aafb-56c2f091950e (Apache-2.0).
noncomputable section

open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal
open QAlgorithms.Papers.Independent.Gap48.P07
open QAlgorithms.Papers.Independent.Next46.P06
open QAlgorithms.Papers.Independent.Claimed50.P05 (graphDomain GraphCore restrictGraph)
open QAlgorithms.Papers.Independent.Renew46.P11 (LaplaceImage)

namespace KernelLaw

set_option linter.unusedSectionVars false

universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

private def exponential (z : ℝ) (s : ℝ≥0) : ℝ := Real.exp (-(s : ℝ) * z)

private theorem exp_bound {z : ℝ} (hz : 0 ≤ z) (s : ℝ≥0) : ‖exponential z s‖ ≤ 1 := by
  rw [exponential, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr s.2) hz)

private theorem exp_int (μ : Measure ℝ≥0) [IsFiniteMeasure μ] {z : ℝ} (hz : 0 ≤ z) :
    Integrable (exponential z) μ :=
  Integrable.of_bound ((by fun_prop [exponential] : Continuous (exponential z)).aestronglyMeasurable)
    1 (Eventually.of_forall (exp_bound hz))

private theorem pos_laplace_unique (μ ν : Measure ℝ≥0) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ z > (0 : ℝ), ∫ s, exponential z s ∂μ = ∫ s, exponential z s ∂ν) : μ = ν := by
  let f : ℝ≥0 → ℝ := (↑)
  have hf : MeasurableEmbedding f := MeasurableEmbedding.subtype_coe measurableSet_Ici
  apply hf.map_injective
  apply Kyprianou.Ch08.StageB.p2m81_finite_measure_eq_of_positive_laplace_eq_public
  · rw [Measure.map_apply hf.measurable measurableSet_Iio]
    have : f ⁻¹' Iio 0 = ∅ := by ext s; exact iff_false_intro (not_lt_of_ge s.2)
    simp [this]
  · rw [Measure.map_apply hf.measurable measurableSet_Iio]
    have : f ⁻¹' Iio 0 = ∅ := by ext s; exact iff_false_intro (not_lt_of_ge s.2)
    simp [this]
  · intro z hz
    have hm : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-z * x))) := by fun_prop
    rw [lintegral_map hm hf.measurable, lintegral_map hm hf.measurable]
    have he : (fun s : ℝ≥0 => ENNReal.ofReal (Real.exp (-z * f s))) =
        fun s => ENNReal.ofReal (exponential z s) := by ext s; simp [exponential, f, mul_comm]
    simp only [he, ← ofReal_integral_eq_lintegral_ofReal (exp_int _ hz.le)
      (Eventually.of_forall fun s => (Real.exp_pos (-(s:ℝ)*z)).le), h z hz]

private structure RealKernel where
  pos : Measure ℝ≥0
  neg : Measure ℝ≥0
  finite_pos : IsFiniteMeasure pos := by infer_instance
  finite_neg : IsFiniteMeasure neg := by infer_instance

attribute [local instance] RealKernel.finite_pos RealKernel.finite_neg

private def RealKernel.value (k : RealKernel) (z : ℝ) : ℝ :=
  (∫ s, exponential z s ∂k.pos) - ∫ s, exponential z s ∂k.neg

private def densityKernel (μ : Measure ℝ≥0) (c : ℝ≥0 → ℝ) (hc : Integrable c μ) : RealKernel :=
  ⟨μ.withDensity (fun s => ENNReal.ofReal (c s)), μ.withDensity (fun s => ENNReal.ofReal (-c s)),
    isFiniteMeasure_withDensity_ofReal hc.2, isFiniteMeasure_withDensity_ofReal hc.neg.2⟩

private theorem densityKernel_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure ℝ≥0} {c : ℝ≥0 → ℝ} (hc : Integrable c μ) {f : ℝ≥0 → E}
    (hp : Integrable (fun s => max (c s) 0 • f s) μ)
    (hn : Integrable (fun s => max (-c s) 0 • f s) μ) :
    (∫ s, f s ∂(densityKernel μ c hc).pos) - (∫ s, f s ∂(densityKernel μ c hc).neg) =
      ∫ s, c s • f s ∂μ := by
  simp only [densityKernel]
  have hp' : AEMeasurable (fun s => ENNReal.ofReal (c s)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable hc.aemeasurable
  have hn' : AEMeasurable (fun s => ENNReal.ofReal (-c s)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable hc.neg.aemeasurable
  rw [integral_withDensity_eq_integral_toReal_smul₀ hp' (.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul₀ hn' (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal']
  rw [← integral_sub hp hn]
  refine integral_congr_ae (.of_forall fun s => ?_)
  dsimp only
  rw [← sub_smul, max_zero_sub_eq_self]

private theorem densityKernel_value (μ : Measure ℝ≥0) (c : ℝ≥0 → ℝ) (hc : Integrable c μ)
    {z : ℝ} (hz : 0 ≤ z) : (densityKernel μ c hc).value z = ∫ s, c s * exponential z s ∂μ := by
  apply densityKernel_integral hc
  · refine hc.norm.mono' ((hc.aemeasurable.max aemeasurable_const).aestronglyMeasurable |>.mul
      (by fun_prop [exponential] : Continuous (exponential z)).aestronglyMeasurable) (.of_forall fun s => ?_)
    rw [smul_eq_mul, norm_mul, Real.norm_of_nonneg (le_max_right _ _)]
    calc _ ≤ max (c s) 0 * 1 := mul_le_mul_of_nonneg_left (exp_bound hz _) (le_max_right _ _)
         _ ≤ _ := by simpa only [mul_one] using (max_le (le_abs_self _) (abs_nonneg _))
  · refine hc.norm.mono' ((hc.neg.aemeasurable.max aemeasurable_const).aestronglyMeasurable |>.mul
      (by fun_prop [exponential] : Continuous (exponential z)).aestronglyMeasurable) (.of_forall fun s => ?_)
    rw [smul_eq_mul, norm_mul, Real.norm_of_nonneg (le_max_right _ _)]
    calc _ ≤ max (-c s) 0 * 1 := mul_le_mul_of_nonneg_left (exp_bound hz _) (le_max_right _ _)
         _ ≤ _ := by simpa only [mul_one] using (max_le (neg_le_abs _) (abs_nonneg _))

private def complexExponential (z : ℂ) (s : ℝ≥0) : ℂ := Complex.exp (-((s : ℝ) : ℂ) * z)

private theorem complexExp_int (μ : Measure ℝ≥0) [IsFiniteMeasure μ] {z : ℂ} (hz : 0 ≤ z.re) :
    Integrable (complexExponential z) μ := by
  refine Integrable.of_bound (by fun_prop [complexExponential]) 1 (.of_forall fun s => ?_)
  rw [complexExponential, Complex.norm_exp, Real.exp_le_one_iff]
  simpa using mul_nonneg s.2 hz

private def RealKernel.symbol (k : RealKernel) (z : ℂ) : ℂ :=
  (∫ s, complexExponential z s ∂k.pos) - ∫ s, complexExponential z s ∂k.neg

private theorem RealKernel.symbol_ofReal (k : RealKernel) (z : ℝ) :
    k.symbol (z : ℂ) = (k.value z : ℂ) := by
  have h (s : ℝ≥0) : complexExponential (z : ℂ) s = (exponential z s : ℂ) := by
    rw [complexExponential, exponential, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg]
  simp only [RealKernel.symbol, RealKernel.value, h, Complex.ofReal_sub, integral_complex_ofReal]

private def nonnegativeMap (μ : Measure ℝ) : Measure ℝ≥0 := μ.map Real.toNNReal

private instance (μ : Measure ℝ) [IsFiniteMeasure μ] : IsFiniteMeasure (nonnegativeMap μ) :=
  Measure.isFiniteMeasure_map _ _

private theorem nonnegativeMap_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure ℝ) {f : ℝ → E} (hf : ContinuousOn f (Ici 0)) (hμ : ∀ᵐ s ∂μ, 0 ≤ s) :
    ∫ s : ℝ≥0, f (s : ℝ) ∂nonnegativeMap μ = ∫ s : ℝ, f s ∂μ := by
  have h : Continuous (fun s : ℝ≥0 => f (s : ℝ)) := hf.comp_continuous NNReal.continuous_coe fun s => s.2
  rw [nonnegativeMap, integral_map measurable_real_toNNReal.aemeasurable h.aestronglyMeasurable]
  exact integral_congr_ae (hμ.mono fun s hs => by simp [Real.coe_toNNReal s hs])

private def complexLaplace (μ : Measure ℝ≥0) (z : ℂ) : ℂ := ∫ s, complexExponential z s ∂μ

private def atom (c : ℝ) (s : ℝ≥0) : Measure ℝ≥0 := ENNReal.ofReal c • Measure.dirac s
private instance (c : ℝ) (s : ℝ≥0) : IsFiniteMeasure (atom c s) :=
  ⟨by simp [atom]⟩

private theorem atom_laplace {c : ℝ} (hc : 0 ≤ c) (s : ℝ≥0) (z : ℂ) :
    complexLaplace (atom c s) z = (c : ℂ) * complexExponential z s := by
  rw [atom, complexLaplace, integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hc, Complex.real_smul]

private theorem atom_mass {c : ℝ} (hc : 0 ≤ c) (s : ℝ≥0) : (atom c s).real univ = c := by
  simp [atom, measureReal_def, ENNReal.toReal_ofReal hc]

private theorem smul_mass (μ : Measure ℝ≥0) (c : ℝ) (hc : 0 ≤ c) :
    (ENNReal.ofReal c • μ).real univ = c * μ.real univ := by
  simp [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc]

private theorem add_mass (μ ν : Measure ℝ≥0) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (μ + ν).real univ = μ.real univ + ν.real univ := by
  simp only [measureReal_def, Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]

private theorem nonnegativeMap_mass (μ : Measure ℝ) : (nonnegativeMap μ).real univ = μ.real univ := by
  rw [measureReal_def, measureReal_def, nonnegativeMap,
    Measure.map_apply measurable_real_toNNReal MeasurableSet.univ, preimage_univ]

private def window (a b : ℝ) : Measure ℝ≥0 := nonnegativeMap (volume.restrict (Ioc a b))

private instance (a b : ℝ) : IsFiniteMeasure (window a b) := inferInstanceAs
  (IsFiniteMeasure (nonnegativeMap (volume.restrict (Ioc a b))))

private theorem window_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContinuousOn f (Ici 0)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ s : ℝ≥0, f (s : ℝ) ∂window a b = ∫ u in a..b, f u := by
  rw [window, nonnegativeMap_integral _ hf, intervalIntegral.integral_of_le hab]
  exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hs => ha.trans hs.1.le

private theorem window_mass {a b : ℝ} (hab : a ≤ b) : (window a b).real univ = b - a := by
  rw [window, nonnegativeMap_mass, measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private def averageMeasure (t : ℝ) : Measure ℝ≥0 := ENNReal.ofReal t⁻¹ • window 0 t

private instance (t : ℝ) : IsFiniteMeasure (averageMeasure t) :=
  ⟨by
    simp only [averageMeasure, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩

private theorem average_mass {t : ℝ} (ht : 0 < t) : (averageMeasure t).real univ = 1 := by
  rw [averageMeasure, smul_mass _ _ (inv_nonneg.mpr ht.le), window_mass ht.le, sub_zero,
    inv_mul_cancel₀ ht.ne']

private theorem exp_interval (z : ℂ) (hz : z ≠ 0) (a b : ℝ) :
    (∫ u in a..b, Complex.exp (-(u : ℂ) * z)) =
      (Complex.exp (-(a : ℂ) * z) - Complex.exp (-(b : ℂ) * z)) / z := by
  let F : ℝ → ℂ := fun u => -(Complex.exp (-(u : ℂ) * z)) / z
  have hF (u : ℝ) : HasDerivAt F (Complex.exp (-(u : ℂ) * z)) u := by
    have hg : HasDerivAt (fun v : ℝ => -(v : ℂ) * z) (-z) u := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt.neg.mul_const z :
        HasDerivAt (fun v : ℝ => -(Complex.ofRealCLM v) * z) (-1 * z) u)
    have he : -(Complex.exp (-(u : ℂ) * z) * -z) / z = Complex.exp (-(u : ℂ) * z) := by
      field_simp
    rw [← he]
    exact hg.cexp.neg.div_const z
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hF u)
    ((by fun_prop : Continuous fun u : ℝ => Complex.exp (-(u : ℂ) * z)).intervalIntegrable _ _)]
  unfold F
  ring

private theorem exp_on_positive (z : ℂ) : ContinuousOn (fun u : ℝ => Complex.exp (-(u : ℂ) * z)) (Ici 0) :=
  (by fun_prop : Continuous (fun u : ℝ => Complex.exp (-(u : ℂ) * z))).continuousOn

private theorem average_laplace {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z ≠ 0) :
    complexLaplace (averageMeasure t) z = cesaroSymbol t z := by
  rw [complexLaplace, averageMeasure, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr ht.le)]
  change t⁻¹ • (∫ s : ℝ≥0, Complex.exp (-((s : ℝ) : ℂ) * z) ∂window 0 t) = _
  rw [window_integral (exp_on_positive z) le_rfl ht.le, exp_interval z hz, cesaroSymbol, if_neg hz,
    Complex.real_smul, Complex.ofReal_inv]
  simp only [Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero]
  ring

private theorem levy_pos (g : BernsteinData) : ∀ᵐ s ∂g.mu, 0 < s := by
  rw [ae_iff]
  simpa only [not_lt, Iic] using g.support_positive

private theorem levy_min (g : BernsteinData) (t : ℝ) (ht : 0 < t) :
    Integrable (fun s : ℝ => min s t) g.mu := by
  refine (g.levy_integrable.const_mul (2 * (1 + t))).mono'
    ((by fun_prop : Continuous fun s => min s t).aestronglyMeasurable) ?_
  filter_upwards [levy_pos g] with s hs
  rw [Real.norm_of_nonneg (le_min hs.le ht.le), mul_div_assoc', le_div_iff₀ (by linarith)]
  rcases le_or_gt s t with h | h
  · rw [min_eq_left h]; nlinarith
  · rw [min_eq_right h.le]; nlinarith

private theorem rate_formula (g : BernsteinData) {t : ℝ} (ht : 0 < t) :
    t * bernsteinRate g t = g.a / 2 * t + g.b + ∫ s, min s t ∂g.mu := by
  rw [bernsteinRate, mul_add, mul_add, ← integral_const_mul]
  have h : ∀ s : ℝ, t * min (s / t) 1 = min s t := by
    intro s; rw [mul_min_of_nonneg _ _ ht.le, mul_one, mul_div_cancel₀ _ ht.ne']
  simp_rw [h, mul_div_cancel₀ _ ht.ne']
  ring

private theorem levy_sfinite (g : BernsteinData) : SFinite g.mu := by
  have : IsFiniteMeasure (g.mu.withDensity fun s => ENNReal.ofReal (min s 1)) :=
    isFiniteMeasure_withDensity_ofReal (levy_min g 1 one_pos).2
  have hm : Measurable fun s : ℝ => ENNReal.ofReal (min s 1) := by fun_prop
  have hac : g.mu ≪ g.mu.withDensity (fun s => ENNReal.ofReal (min s 1)) := by
    refine withDensity_absolutelyContinuous' hm.aemeasurable ?_
    filter_upwards [levy_pos g] with s hs
    exact (ENNReal.ofReal_pos.mpr (lt_min hs one_pos)).ne'
  exact sFinite_of_absolutelyContinuous hac

private theorem norm_complexExp {z : ℂ} (hz : 0 ≤ z.re) {s : ℝ} (hs : 0 ≤ s) :
    ‖Complex.exp (-(s : ℂ) * z)‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  simpa using mul_nonneg hs hz

/-- A mixture, over jump sizes `s`, of Lebesgue measures on intervals `(a s,b s]`. -/
private def windowMix (μ : Measure ℝ) (a b : ℝ → ℝ) : Measure ℝ≥0 :=
  ((volume.prod μ).restrict {p : ℝ × ℝ | p.1 ∈ Ioc (a p.2) (b p.2)}).map
    (fun p => Real.toNNReal p.1)

private theorem windowMix_set_measurable {a b : ℝ → ℝ} (ha : Measurable a) (hb : Measurable b) :
    MeasurableSet {p : ℝ × ℝ | p.1 ∈ Ioc (a p.2) (b p.2)} :=
  (measurableSet_lt (ha.comp measurable_snd) measurable_fst).inter
    (measurableSet_le measurable_fst (hb.comp measurable_snd))

private theorem windowMix_univ (μ : Measure ℝ) [SFinite μ] (a b : ℝ → ℝ)
    (ha : Measurable a) (hb : Measurable b) :
    windowMix μ a b univ = ∫⁻ s, ENNReal.ofReal (b s - a s) ∂μ := by
  have hm : Measurable (fun p : ℝ × ℝ => Real.toNNReal p.1) := measurable_real_toNNReal.comp measurable_fst
  rw [windowMix, Measure.map_apply hm MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ, Measure.prod_apply_symm (windowMix_set_measurable ha hb)]
  apply lintegral_congr
  intro s
  change volume (Ioc (a s) (b s)) = _
  exact Real.volume_Ioc

private theorem windowMix_finite (μ : Measure ℝ) [SFinite μ] (a b : ℝ → ℝ)
    (ha : Measurable a) (hb : Measurable b) (hi : Integrable (fun s => b s - a s) μ) :
    IsFiniteMeasure (windowMix μ a b) := by
  constructor
  rw [windowMix_univ μ a b ha hb]
  have H := (isFiniteMeasure_withDensity_ofReal hi.2).measure_univ_lt_top
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at H
  exact H

private theorem windowMix_mass (μ : Measure ℝ) [SFinite μ] (a b : ℝ → ℝ)
    (ha : Measurable a) (hb : Measurable b) (hi : Integrable (fun s => b s - a s) μ)
    (h : ∀ᵐ s ∂μ, a s ≤ b s) : (windowMix μ a b).real univ = ∫ s, (b s - a s) ∂μ := by
  rw [measureReal_def, windowMix_univ μ a b ha hb,
    ← ofReal_integral_eq_lintegral_ofReal hi (h.mono fun s hs => sub_nonneg.mpr hs),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae (h.mono fun s hs => sub_nonneg.mpr hs))]

private theorem windowMix_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (μ : Measure ℝ) [SFinite μ] (a b : ℝ → ℝ) (ha : Measurable a) (hb : Measurable b)
    (h : ∀ᵐ s ∂μ, 0 ≤ a s ∧ a s ≤ b s) (hi : Integrable (fun s => b s - a s) μ)
    {f : ℝ → E} (hf : ContinuousOn f (Ici 0)) (C : ℝ) (hC : ∀ s ≥ (0 : ℝ), ‖f s‖ ≤ C) :
    (∫ s : ℝ≥0, f (s : ℝ) ∂windowMix μ a b) = ∫ s, (∫ u in a s..b s, f u) ∂μ := by
  let J := {p : ℝ × ℝ | p.1 ∈ Ioc (a p.2) (b p.2)}
  let φ : ℝ × ℝ → ℝ≥0 := fun p => Real.toNNReal p.1
  have hJ : MeasurableSet J := windowMix_set_measurable ha hb
  have hc : Continuous (fun s : ℝ≥0 => f (s : ℝ)) :=
    hf.comp_continuous NNReal.continuous_coe fun s => s.2
  have hφ : Continuous φ := continuous_real_toNNReal.comp continuous_fst
  have hfin : IsFiniteMeasure ((volume.prod μ).restrict J) := by
    have := windowMix_finite μ a b ha hb hi
    constructor
    have hw : windowMix μ a b univ = ((volume.prod μ).restrict J) univ := by
      rw [windowMix, Measure.map_apply hφ.measurable MeasurableSet.univ, preimage_univ]
    rw [← hw]
    exact measure_lt_top _ _
  have hI : Integrable (fun p => f (φ p : ℝ)) ((volume.prod μ).restrict J) :=
    Integrable.of_bound (hc.comp hφ).aestronglyMeasurable C (.of_forall fun p => hC _ (φ p).2)
  rw [windowMix, integral_map hφ.measurable.aemeasurable hc.aestronglyMeasurable, ← integral_indicator hJ,
    integral_prod_symm _ ((integrable_indicator_iff hJ).mpr hI)]
  refine integral_congr_ae (h.mono fun s hs => ?_)
  dsimp only
  rw [intervalIntegral.integral_of_le hs.2, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (.of_forall fun u => ?_)
  by_cases hu : u ∈ Ioc (a s) (b s)
  · have hmem : (u,s) ∈ J := hu
    change J.indicator (fun p => f (φ p : ℝ)) (u,s) = _
    rw [indicator_of_mem hmem, indicator_of_mem hu]
    simp only [φ, Real.coe_toNNReal _ (hs.1.trans hu.1.le)]
  · have hmem : (u,s) ∉ J := hu
    change J.indicator (fun p => f (φ p : ℝ)) (u,s) = _
    rw [indicator_of_notMem hmem, indicator_of_notMem hu]

private theorem windowMix_laplace (μ : Measure ℝ) [SFinite μ] (a b : ℝ → ℝ)
    (ha : Measurable a) (hb : Measurable b) (h : ∀ᵐ s ∂μ, 0 ≤ a s ∧ a s ≤ b s)
    (hi : Integrable (fun s => b s - a s) μ) {z : ℂ} (hz : 0 ≤ z.re) :
    complexLaplace (windowMix μ a b) z = ∫ s, (∫ u in a s..b s, Complex.exp (-(u : ℂ) * z)) ∂μ :=
  windowMix_integral μ a b ha hb h hi (exp_on_positive z) 1 (fun _ hs => norm_complexExp hz hs)

private theorem neg_window_length (g : BernsteinData) (t : ℝ) (_ht : 0 < t) :
    (fun s => s + t - max s t) =ᵐ[g.mu] (fun s => min s t) :=
  (levy_pos g).mono fun s _ => by linarith [min_add_max s t]

private def avgBernstein (g : BernsteinData) (t : ℝ) (ht : 0 < t) : RealKernel := by
  have : SFinite g.mu := levy_sfinite g
  let P := windowMix g.mu (fun _ => 0) (fun s => min s t)
  let N := windowMix g.mu (fun s => max s t) (fun s => s + t)
  have : IsFiniteMeasure P := windowMix_finite _ _ _ measurable_const (by fun_prop)
    (by simpa using levy_min g t ht)
  have : IsFiniteMeasure N := windowMix_finite _ _ _ (by fun_prop) (by fun_prop)
    ((levy_min g t ht).congr (neg_window_length g t ht).symm)
  let c := ENNReal.ofReal t⁻¹
  refine ⟨c • (atom g.b 0 + (ENNReal.ofReal g.a • window 0 t) + P),
    c • (atom g.b t.toNNReal + N), ⟨?_⟩, ⟨?_⟩⟩
  · rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by
      rw [Measure.add_apply, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩, measure_lt_top P _⟩)
  · rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

private theorem avgBernstein_mass (g : BernsteinData) (t : ℝ) (ht : 0 < t) :
    (avgBernstein g t ht).pos.real univ + (avgBernstein g t ht).neg.real univ = 2 * bernsteinRate g t := by
  have : SFinite g.mu := levy_sfinite g
  let P := windowMix g.mu (fun _ => 0) (fun s => min s t)
  let N := windowMix g.mu (fun s => max s t) (fun s => s + t)
  have hp : (∀ᵐ s ∂g.mu, (0 : ℝ) ≤ min s t) := (levy_pos g).mono fun s hs => le_min hs.le ht.le
  have hn : (∀ᵐ s ∂g.mu, max s t ≤ s + t) := (levy_pos g).mono fun s hs => max_le (by linarith) (by linarith)
  have hP := windowMix_mass g.mu (fun _ => 0) (fun s => min s t) measurable_const
    (by fun_prop) (by simpa using levy_min g t ht) hp
  have hN := windowMix_mass g.mu (fun s => max s t) (fun s => s + t) (by fun_prop)
    (by fun_prop) ((levy_min g t ht).congr (neg_window_length g t ht).symm) hn
  have : IsFiniteMeasure P := windowMix_finite _ _ _ measurable_const (by fun_prop)
    (by simpa using levy_min g t ht)
  have : IsFiniteMeasure N := windowMix_finite _ _ _ (by fun_prop) (by fun_prop)
    ((levy_min g t ht).congr (neg_window_length g t ht).symm)
  have : IsFiniteMeasure (ENNReal.ofReal g.a • window 0 t) := ⟨by
    rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  simp only [avgBernstein, smul_mass _ _ (inv_nonneg.mpr ht.le)]
  change t⁻¹ * (atom g.b 0 + ENNReal.ofReal g.a • window 0 t + P).real univ +
    t⁻¹ * (atom g.b t.toNNReal + N).real univ = _
  rw [add_mass, add_mass, add_mass, atom_mass g.b_nonneg, atom_mass g.b_nonneg,
    smul_mass _ _ g.a_nonneg, window_mass ht.le, hP, hN, integral_congr_ae (neg_window_length g t ht)]
  simp only [sub_zero]
  apply (mul_left_cancel₀ ht.ne')
  rw [show t * (2 * bernsteinRate g t) = 2 * (t * bernsteinRate g t) by ring, rate_formula g ht]
  field_simp
  ring

private theorem windowMix_inner_integrable (g : BernsteinData) {z : ℂ} (hz : 0 ≤ z.re)
    (a b : ℝ → ℝ) (hm : Measurable a) (hn : Measurable b)
    (h : ∀ᵐ s ∂g.mu, 0 ≤ a s ∧ a s ≤ b s) (hi : Integrable (fun s => b s - a s) g.mu) :
    Integrable (fun s => ∫ u in a s..b s, Complex.exp (-(u : ℂ) * z)) g.mu := by
  have hcont : Continuous (fun u : ℝ => Complex.exp (-(u : ℂ) * z)) := by fun_prop
  have hmeas : Measurable (fun s => ∫ u in a s..b s, Complex.exp (-(u : ℂ) * z)) := by
    have H : Continuous (fun x : ℝ => ∫ u in (0 : ℝ)..x, Complex.exp (-(u : ℂ) * z)) :=
      intervalIntegral.continuous_primitive (μ := volume) (fun x y => hcont.intervalIntegrable x y) 0
    have he : ∀ s, (∫ u in a s..b s, Complex.exp (-(u : ℂ) * z)) =
        (∫ u in (0 : ℝ)..b s, Complex.exp (-(u : ℂ) * z)) -
        (∫ u in (0 : ℝ)..a s, Complex.exp (-(u : ℂ) * z)) := fun s =>
      eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _))
    simp_rw [he]
    exact (H.measurable.comp hn).sub (H.measurable.comp hm)
  refine hi.mono' hmeas.aestronglyMeasurable (h.mono fun s hs => ?_)
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun u : ℝ => Complex.exp (-(u : ℂ) * z)) (a := a s) (b := b s) (C := 1)
    (fun u hu => norm_complexExp hz (by rw [uIoc_of_le hs.2] at hu; exact hs.1.trans hu.1.le))
  simpa only [abs_of_nonneg (sub_nonneg.mpr hs.2), one_mul] using hb

-- Compute the transform of the two window mixtures and the drift atoms.
private theorem avgBernstein_symbol (g : BernsteinData) (t : ℝ) (ht : 0 < t)
    (z : ℂ) (hz : 0 < z.re) : (avgBernstein g t ht).symbol z = cesaroSymbol t z * bernsteinValue g z := by
  have : SFinite g.mu := levy_sfinite g
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  let P := windowMix g.mu (fun _ => 0) (fun s => min s t)
  let N := windowMix g.mu (fun s => max s t) (fun s => s + t)
  have hp : (∀ᵐ s ∂g.mu, (0 : ℝ) ≤ 0 ∧ 0 ≤ min s t) := (levy_pos g).mono fun s hs =>
    ⟨le_rfl, le_min hs.le ht.le⟩
  have hn : (∀ᵐ s ∂g.mu, 0 ≤ max s t ∧ max s t ≤ s + t) := (levy_pos g).mono fun s hs =>
    ⟨le_max_of_le_right ht.le, max_le (by linarith) (by linarith)⟩
  have hiP : Integrable (fun s => min s t - 0) g.mu := by simpa using levy_min g t ht
  have hiN := (levy_min g t ht).congr (neg_window_length g t ht).symm
  have : IsFiniteMeasure P := windowMix_finite _ _ _ measurable_const (by fun_prop) hiP
  have : IsFiniteMeasure N := windowMix_finite _ _ _ (by fun_prop) (by fun_prop) hiN
  have : IsFiniteMeasure (ENNReal.ofReal g.a • window 0 t) := ⟨by
    rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hsA : (∫ s, complexExponential z s ∂(ENNReal.ofReal g.a • window 0 t)) =
      (g.a : ℂ) * (∫ u in (0 : ℝ)..t, Complex.exp (-(u : ℂ) * z)) := by
    rw [integral_smul_measure, ENNReal.toReal_ofReal g.a_nonneg, Complex.real_smul]
    congr 1
    exact window_integral (exp_on_positive z) le_rfl ht.le
  have hP := windowMix_laplace g.mu (fun _ => 0) (fun s => min s t) measurable_const
    (by fun_prop) hp hiP hz.le
  have hN := windowMix_laplace g.mu (fun s => max s t) (fun s => s + t) (by fun_prop)
    (by fun_prop) hn hiN hz.le
  have hDiff : (∫ s, ∫ u in (0 : ℝ)..min s t, Complex.exp (-(u : ℂ) * z) ∂volume ∂g.mu) -
      (∫ s, ∫ u in max s t..s + t, Complex.exp (-(u : ℂ) * z) ∂volume ∂g.mu) =
      ((1 - Complex.exp (-(t : ℂ) * z)) / z) * ∫ s, (1 - Complex.exp (-(s : ℂ) * z)) ∂g.mu := by
    rw [← integral_sub (windowMix_inner_integrable g hz.le _ _ measurable_const (by fun_prop) hp hiP)
      (windowMix_inner_integrable g hz.le _ _ (by fun_prop) (by fun_prop) hn hiN), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun s => ?_)
    dsimp only
    rw [exp_interval z hz0, exp_interval z hz0, Complex.ofReal_add]
    have hh : Complex.exp (-(↑s + ↑t) * z) = Complex.exp (-(s : ℂ) * z) * Complex.exp (-(t : ℂ) * z) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hh]
    simp only [Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero]
    rcases le_total s t with h | h
    · rw [min_eq_left h, max_eq_right h]; ring
    · rw [min_eq_right h, max_eq_left h]; ring
  change (∫ s, complexExponential z s ∂(ENNReal.ofReal t⁻¹ • (atom g.b 0 + ENNReal.ofReal g.a • window 0 t + P))) -
    (∫ s, complexExponential z s ∂(ENNReal.ofReal t⁻¹ • (atom g.b t.toNNReal + N))) = _
  rw [integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr ht.le),
    integral_add_measure (complexExp_int _ hz.le) (complexExp_int _ hz.le),
    integral_add_measure (complexExp_int _ hz.le) (complexExp_int _ hz.le),
    integral_add_measure (complexExp_int _ hz.le) (complexExp_int _ hz.le), hsA]
  change t⁻¹ • (complexLaplace (atom g.b 0) z + _ + complexLaplace P z) -
    t⁻¹ • (complexLaplace (atom g.b t.toNNReal) z + complexLaplace N z) = _
  rw [atom_laplace g.b_nonneg, atom_laplace g.b_nonneg, hP, hN,
    exp_interval z hz0, cesaroSymbol, if_neg hz0, bernsteinValue]
  simp only [complexExponential, NNReal.coe_zero, Complex.ofReal_zero, neg_zero, zero_mul,
    Complex.exp_zero, mul_one, Real.coe_toNNReal _ ht.le, Complex.real_smul, Complex.ofReal_inv]
  have E (a b p n c : ℂ) : c * (a + p) - c * (b + n) = c * (a - b + (p - n)) := by ring
  rw [E, hDiff]
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  field_simp
  ring

private theorem RealKernel.upper (k : RealKernel) {f : ℂ → ℂ}
    (hf : ∀ z : ℂ, 0 < z.re → f z = k.symbol z) : LaplaceImage f ∧ laplaceNorm f ≤ k.pos.real univ + k.neg.real univ := by
  let μ := k.pos + k.neg
  have : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (k.pos + k.neg))
  have hp : k.pos ≪ μ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hn : k.neg ≪ μ := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  let p : ℝ≥0 → ℂ := fun s => ((k.pos.rnDeriv μ s).toReal : ℂ)
  let n : ℝ≥0 → ℂ := fun s => ((k.neg.rnDeriv μ s).toReal : ℂ)
  have hip : Integrable p μ := Complex.ofRealCLM.integrable_comp Measure.integrable_toReal_rnDeriv
  have hin : Integrable n μ := Complex.ofRealCLM.integrable_comp Measure.integrable_toReal_rnDeriv
  suffices H : FiniteRep f (μ,fun s => p s - n s) by
    refine ⟨⟨_,_,H⟩,(csInf_le ?_ (show (∫ s, ‖p s - n s‖ ∂μ) ∈
      {r | ∃ d, FiniteRep f d ∧ r = ∫ s, ‖d.2 s‖ ∂d.1} from ⟨_,H,rfl⟩)).trans ?_⟩
    · refine ⟨0,?_⟩
      rintro _ ⟨d,_,rfl⟩
      exact integral_nonneg fun _ => norm_nonneg _
    · apply (integral_mono (hip.sub hin).norm (hip.norm.add hin.norm) (fun s => norm_sub_le _ _)).trans
      simp only [Pi.add_apply]
      rw [integral_add hip.norm hin.norm]
      have mass (ν : Measure ℝ≥0) [IsFiniteMeasure ν] (h : ν ≪ μ) :
          (∫ s, ‖((ν.rnDeriv μ s).toReal : ℂ)‖ ∂μ) = ν.real univ := by
        simpa [integral_const] using integral_rnDeriv_smul (f := fun _ => (1:ℝ)) h
      exact le_of_eq (congrArg₂ (· + ·) (mass _ hp) (mass _ hn))
  refine ⟨inferInstanceAs (IsFiniteMeasure μ), hip.sub hin, fun z hz => ?_⟩
  have hbound : ∀ s, ‖complexExponential z s‖ ≤ 1 := fun s => norm_complexExp hz.le s.2
  have hm : Continuous (complexExponential z) := by fun_prop [complexExponential]
  have hint (d : ℝ≥0 → ℂ) (hd : Integrable d μ) :
      Integrable (fun s => complexExponential z s * d s) μ := by
    refine hd.norm.mono' (hm.aestronglyMeasurable.mul hd.aestronglyMeasurable) (.of_forall fun s => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hbound s)
  refine ⟨hint _ (hip.sub hin), ?_⟩
  rw [hf z hz, RealKernel.symbol]
  change _ = ∫ s, complexExponential z s * (p s - n s) ∂μ
  simp only [mul_sub]
  rw [integral_sub (hint p hip) (hint n hin)]
  rw [← Measure.withDensity_rnDeriv_eq _ _ hp, ← Measure.withDensity_rnDeriv_eq _ _ hn,
    integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _) (Measure.rnDeriv_lt_top _ _),
    integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _) (Measure.rnDeriv_lt_top _ _)]
  simp only [p, n, Complex.real_smul, mul_comm]


private theorem sepAvg (g : BernsteinData) (t : ℝ) (ht : 0 < t) :
    (avgBernstein g t ht).pos (Ici t.toNNReal) = 0 ∧
    (avgBernstein g t ht).neg (Iio t.toNNReal) = 0 := by
  haveI : SFinite g.mu := levy_sfinite g
  have hm : Measurable (fun p : ℝ × ℝ => Real.toNNReal p.1) := measurable_real_toNNReal.comp measurable_fst
  have hp : windowMix g.mu (fun _ => 0) (fun s => min s t) (Ici t.toNNReal) = 0 := by
    rw [windowMix,Measure.map_apply hm measurableSet_Ici,Measure.restrict_apply (hm measurableSet_Ici)]
    apply measure_mono_null (t := ({t} : Set ℝ) ×ˢ (univ : Set ℝ)) _ (by simp)
    rintro ⟨a,b⟩ ⟨h,h0,h1⟩
    change t.toNNReal ≤ a.toNNReal at h
    have ha : t ≤ a := by simpa [Real.coe_toNNReal,ht.le,show 0 ≤ a from le_of_lt h0] using
      (show (t.toNNReal:ℝ) ≤ a.toNNReal from h)
    exact ⟨le_antisymm (h1.trans (min_le_right _ _)) ha,trivial⟩
  have hw : window 0 t (Ici t.toNNReal) = 0 := by
    rw [window,nonnegativeMap,Measure.map_apply measurable_real_toNNReal measurableSet_Ici,
      Measure.restrict_apply (measurable_real_toNNReal measurableSet_Ici)]
    apply measure_mono_null (t := ({t} : Set ℝ)) _ (by simp)
    rintro a ⟨h,h0,h1⟩
    exact le_antisymm h1 (by simpa [Real.coe_toNNReal,ht.le,h0.le] using
      (show (t.toNNReal:ℝ) ≤ a.toNNReal from h))
  have hn : windowMix g.mu (fun s => max s t) (fun s => s+t) (Iio t.toNNReal) = 0 := by
    rw [windowMix,Measure.map_apply hm measurableSet_Iio,Measure.restrict_apply (hm measurableSet_Iio)]
    apply measure_mono_null (t := (∅ : Set (ℝ × ℝ))) _ (by simp)
    rintro ⟨a,b⟩ ⟨h,h0,h1⟩
    exact (not_lt_of_ge (Real.toNNReal_le_toNNReal ((le_max_right b t).trans h0.le)) h).elim
  have h0 : (0 : ℝ≥0) < t.toNNReal := Real.toNNReal_pos.mpr ht
  simp [avgBernstein,Measure.add_apply,Measure.smul_apply,atom,Measure.dirac_apply,
    hp,hw,hn,not_le.mpr h0]

private theorem noLoss (k l : RealKernel) (t : ℝ≥0)
    (hp : k.pos (Ici t) = 0) (hn : k.neg (Iio t) = 0)
    (he : ∀ z : ℝ, 0 < z → k.value z = l.value z) :
    k.pos.real univ + k.neg.real univ ≤ l.pos.real univ + l.neg.real univ := by
  have h : k.pos + l.neg = l.pos + k.neg := by
    apply pos_laplace_unique
    intro z hz
    rw [integral_add_measure (exp_int _ hz.le) (exp_int _ hz.le),
      integral_add_measure (exp_int _ hz.le) (exp_int _ hz.le)]
    have H := he z hz
    unfold RealKernel.value at H
    linarith
  have h₁ := congrArg (fun μ : Measure ℝ≥0 => μ (Iio t)) h
  have h₂ := congrArg (fun μ : Measure ℝ≥0 => μ (Ici t)) h
  simp only [Measure.add_apply,hn,hp,add_zero,zero_add] at h₁ h₂
  apply add_le_add
  · apply ENNReal.toReal_mono (measure_ne_top _ _)
    rw [← measure_add_measure_compl (μ := k.pos) (s := Iio t) measurableSet_Iio,compl_Iio,hp,add_zero]
    exact (le_self_add.trans h₁.le).trans (measure_mono (subset_univ _))
  · apply ENNReal.toReal_mono (measure_ne_top _ _)
    rw [← measure_add_measure_compl (μ := k.neg) (s := Ici t) measurableSet_Ici,compl_Ici,hn,add_zero]
    exact (le_add_self.trans h₂.ge).trans (measure_mono (subset_univ _))

private theorem minMass {f : ℂ → ℂ} (k : RealKernel)
    (hf : ∀ z : ℂ, 0 < z.re → f z = k.symbol z)
    (t : ℝ≥0) (hp : k.pos (Ici t) = 0) (hn : k.neg (Iio t) = 0)
    (d) (hd : FiniteRep f d) :
    k.pos.real univ + k.neg.real univ ≤ ∫ s, ‖d.2 s‖ ∂d.1 := by
  let c := fun s => (d.2 s).re
  have hc : Integrable c d.1 := Complex.reCLM.integrable_comp hd.2.1
  let l := densityKernel d.1 c hc
  have he (z : ℝ) (hz : 0 < z) : k.value z = l.value z := by
    have hi := hd.2.2 (z : ℂ) hz
    have hh := congrArg Complex.reCLM ((hf (z:ℂ) hz).symm.trans hi.2)
    rw [RealKernel.symbol_ofReal,← Complex.reCLM.integral_comp_comm hi.1] at hh
    rw [show l.value z = ∫ s, c s * exponential z s ∂d.1 from densityKernel_value _ _ _ hz.le]
    refine hh.trans (integral_congr_ae (.of_forall fun s => ?_))
    have hexp : Complex.exp (-((s : ℝ) : ℂ) * (z:ℂ)) = (exponential z s : ℂ) := by
      rw [exponential,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg]
    dsimp only
    rw [hexp]
    simp [c,mul_comm]
  apply (noLoss k l t hp hn he).trans
  have hmass (a : ℝ≥0 → ℝ) (ha : Integrable a d.1) :
      (d.1.withDensity fun s => ENNReal.ofReal (a s)).real univ = ∫ s, max (a s) 0 ∂d.1 := by
    rw [Measure.real,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
    change (∫⁻ s, (ENNReal.ofReal ∘ a) s ∂d.1).toReal = _
    rw [← integral_toReal (ENNReal.measurable_ofReal.comp_aemeasurable ha.aemeasurable)
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp [ENNReal.toReal_ofReal']
  have hi (a : ℝ≥0 → ℝ) (ha : Integrable a d.1) : Integrable (fun s => max (a s) 0) d.1 := by
    refine ha.norm.mono' (ha.aemeasurable.max aemeasurable_const).aestronglyMeasurable (.of_forall fun s => ?_)
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  dsimp only [l,densityKernel]
  rw [hmass _ hc,hmass (fun s => -c s) hc.neg,← integral_add (hi _ hc) (hi (fun s => -c s) hc.neg)]
  apply integral_mono ((hi _ hc).add (hi (fun s => -c s) hc.neg)) hd.2.1.norm
  intro s
  change max (c s) 0 + max (-c s) 0 ≤ ‖d.2 s‖
  have hc0 : |c s| ≤ ‖d.2 s‖ := Complex.abs_re_le_norm _
  exact le_trans (by rcases le_total 0 (c s) with h|h <;> simp [* ,abs_of_nonneg,abs_of_nonpos] <;> grind) hc0

end KernelLaw
open KernelLaw
theorem solution (g : BernsteinData) (t : ℝ) (ht : 0 < t) :
    LaplaceImage (fun z => cesaroSymbol t z * bernsteinValue g z) ∧
    laplaceNorm (fun z => cesaroSymbol t z * bernsteinValue g z) = 2 * bernsteinRate g t := by
  let k := avgBernstein g t ht
  have H : ∀ z : ℂ, 0 < z.re → cesaroSymbol t z * bernsteinValue g z = k.symbol z :=
    fun z hz => (avgBernstein_symbol g t ht z hz).symm
  obtain ⟨hi,hu⟩ := k.upper (f := fun z => cesaroSymbol t z * bernsteinValue g z) H
  rw [← avgBernstein_mass g t ht]
  refine ⟨hi,le_antisymm hu ?_⟩
  obtain ⟨μ,c,hμ,hc,hr⟩ := hi
  obtain ⟨hp,hn⟩ := sepAvg g t ht
  refine le_csInf ⟨_,(μ,c),⟨hμ,hc,hr⟩,rfl⟩ ?_
  rintro _ ⟨d,hd,rfl⟩
  exact minMass k H t.toNNReal hp hn d hd
end
