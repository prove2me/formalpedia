-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Gap48.P07.rate_characterization
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-17T00:03:17.852544+00:00
-- url     : https://prove2.me/submissions/03acd67f-7fba-4131-86e8-57f2bc2c722b

import Definitions.hex_a4.hex_d2.Def_QAlgorithms_Papers_Independent_Gap48_P07
import Theorems.hex_39.hex_74.Thm_QAlgorithms_Papers_Independent_Gap48_P07_prescribed_rate
import Theorems.hex_4c.hex_ed.Thm_QAlgorithms_Papers_Independent_Gap48_P07_bernstein_rate_bounds

-- Portions adapted from bhiaibogf, Prove2Me submission 52170e66-9100-4434-aafb-56c2f091950e (Apache-2.0).
noncomputable section

open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal
open QAlgorithms.Papers.Independent.Gap48.P07
open QAlgorithms.Papers.Independent.Next46.P06

namespace PrescribedRate

set_option linter.unusedSectionVars false

universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
private def exponential (z : ℝ) (s : ℝ≥0) : ℝ := Real.exp (-(s : ℝ) * z)

private structure RealKernel where
  pos : Measure ℝ≥0
  neg : Measure ℝ≥0
  finite_pos : IsFiniteMeasure pos := by infer_instance
  finite_neg : IsFiniteMeasure neg := by infer_instance

attribute [local instance] RealKernel.finite_pos RealKernel.finite_neg

private def RealKernel.value (k : RealKernel) (z : ℝ) : ℝ :=
  (∫ s, exponential z s ∂k.pos) - ∫ s, exponential z s ∂k.neg

private def RealKernel.ofMeasure (μ : Measure ℝ≥0) [IsFiniteMeasure μ] : RealKernel := ⟨μ, 0, inferInstance, inferInstance⟩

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

private theorem bounded_rate_moment (g : BernsteinData)
    (h : Asymptotics.IsBigO atTop (fun t => t * bernsteinRate g t) (fun _ => (1:ℝ))) :
    g.a = 0 ∧ Integrable (fun s : ℝ => s) g.mu := by
  obtain ⟨C, hC⟩ := h.bound
  obtain ⟨N, hN⟩ := eventually_atTop.mp hC
  have hbound (t : ℝ) (ht : 0 < t) (ht' : N ≤ t) :
      g.a / 2 * t + g.b + ∫ s, min s t ∂g.mu ≤ C := by
    rw [← rate_formula g ht]
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs, norm_one, mul_one] using hN t ht')
  have hnon (t : ℝ) (ht : 0 < t) : 0 ≤ ∫ s, min s t ∂g.mu :=
    integral_nonneg_of_ae ((levy_pos g).mono fun s hs => le_min hs.le ht.le)
  have hzero : g.a = 0 := by
    by_contra ha
    have hap : 0 < g.a := lt_of_le_of_ne g.a_nonneg (Ne.symm ha)
    let t := max 1 (max N (C / (g.a / 2) + 1))
    have ht : 0 < t := zero_lt_one.trans_le (le_max_left _ _)
    have ht' : N ≤ t := (le_max_left _ _).trans (le_max_right _ _)
    have hc : C / (g.a / 2) < t := (by linarith : C / (g.a / 2) < C / (g.a / 2) + 1).trans_le
      ((le_max_right _ _).trans (le_max_right _ _))
    have H := (div_lt_iff₀ (by positivity : 0 < g.a / 2)).mp hc
    linarith [hbound t ht ht', hnon t ht, g.b_nonneg]
  refine ⟨hzero, measurable_id.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal ((levy_pos g).mono fun _ hs => hs.le)]
  let A : ℕ → ℝ := fun n => max 1 (max N n)
  have hm : Monotone A := fun n m h => max_le_max_left _ (max_le_max_left _ (by exact_mod_cast h))
  have hA (n : ℕ) : 0 < A n := zero_lt_one.trans_le (le_max_left _ _)
  have hAN (n : ℕ) : N ≤ A n := (le_max_left _ _).trans (le_max_right _ _)
  let F : ℕ → ℝ → ℝ≥0∞ := fun n s => ENNReal.ofReal (min s (A n))
  have hs (s : ℝ) : ENNReal.ofReal s = ⨆ n, F n s := by
    apply le_antisymm
    · obtain ⟨n, hn⟩ := exists_nat_gt s
      exact (show ENNReal.ofReal s = F n s by change _ = ENNReal.ofReal (min s (A n)); rw [min_eq_left (hn.le.trans ((le_max_right _ _).trans (le_max_right _ _)))]).le.trans (le_iSup (fun n : ℕ => F n s) n)
    · exact iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _)
  simp_rw [hs]
  rw [lintegral_iSup (f := F) (fun n => show Measurable (fun s => ENNReal.ofReal (min s (A n))) by fun_prop) (fun n m h s => ENNReal.ofReal_le_ofReal (min_le_min_left _ (hm h)))]
  refine lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.ofReal_lt_top (r := C))
  change (∫⁻ s, ENNReal.ofReal (min s (A n)) ∂g.mu) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal (levy_min g _ (hA n))
    ((levy_pos g).mono fun s hs => le_min hs.le (hA n).le)]
  apply ENNReal.ofReal_le_ofReal
  have hb := hbound _ (hA n) (hAN n)
  rw [hzero] at hb
  linarith [g.b_nonneg]

private def momentMeasure (g : BernsteinData) := windowMix g.mu (fun _ => 0) id

private theorem moment_symbol (g : BernsteinData) (ha : g.a = 0) (hm : Integrable (fun s : ℝ => s) g.mu)
    (z : ℂ) (hz : 0 < z.re) :
    let H := atom g.b 0 + momentMeasure g
    bernsteinValue g z = z * complexLaplace H z := by
  have : SFinite g.mu := levy_sfinite g
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hNN : ∀ᵐ s ∂g.mu, (0 : ℝ) ≤ 0 ∧ 0 ≤ s := (levy_pos g).mono fun s hs => ⟨le_rfl, hs.le⟩
  have hi : Integrable (fun s : ℝ => id s - 0) g.mu := by simpa using hm
  have : IsFiniteMeasure (momentMeasure g) := windowMix_finite _ _ _ measurable_const measurable_id hi
  simp only [bernsteinValue, ha, Complex.ofReal_zero, zero_add, complexLaplace]
  rw [integral_add_measure (complexExp_int _ hz.le) (complexExp_int _ hz.le)]
  change (g.b : ℂ) * z + _ = z * (complexLaplace (atom g.b 0) z + complexLaplace (momentMeasure g) z)
  rw [atom_laplace g.b_nonneg, momentMeasure, windowMix_laplace _ _ _ measurable_const measurable_id hNN hi hz.le]
  simp only [complexExponential, NNReal.coe_zero, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, mul_one]
  rw [mul_add, ← integral_const_mul, mul_comm z (g.b:ℂ)]
  congr 1
  apply integral_congr_ae
  refine .of_forall fun s => ?_
  dsimp only [id]
  rw [exp_interval z hz0, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, mul_div_cancel₀ _ hz0]

open QAlgorithms.Papers.Independent.Renew46.P11 (LaplaceImage CompletelyMonotone)
open scoped ContDiff
set_option maxHeartbeats 800000

private theorem shape (g : BernsteinData) (r : ℝ → ℝ)
    (he : ∀ t, 0 < t → r t = bernsteinRate g t) :
    MonotoneOn (fun t => t*r t) (Ioi 0) ∧ ConcaveOn ℝ (Ioi 0) (fun t => t*r t) := by
  have F (x : ℝ) (hx : 0 < x) :
      x*r x = g.a/2*x+g.b+∫ s, min s x ∂g.mu := by rw [he x hx,rate_formula g hx]
  constructor
  · intro x hx y hy h
    dsimp only
    rw [F _ hx,F _ hy]
    exact add_le_add (add_le_add_left (mul_le_mul_of_nonneg_left h (div_nonneg g.a_nonneg zero_le_two)) _)
      (integral_mono (levy_min g x hx) (levy_min g y hy) (fun s => min_le_min le_rfl h))
  refine ⟨convex_Ioi _,?_⟩
  intro x hx y hy a b ha hb hab
  have hc : 0 < a*x+b*y := (convex_Ioi (0:ℝ)) hx hy ha hb hab
  simp only [smul_eq_mul,F _ hx,F _ hy,F _ hc]
  have hi := (levy_min g x hx).const_mul a
  have hj := (levy_min g y hy).const_mul b
  have H : (∫ s, a * min s x + b * min s y ∂g.mu) ≤ ∫ s, min s (a*x+b*y) ∂g.mu := by
    apply integral_mono (hi.add hj) (levy_min g _ hc)
    intro s
    apply le_min
    · calc _ ≤ a*s+b*s := add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
                             (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)
           _ = s := by rw [← add_mul,hab,one_mul]
    · exact add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) ha)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
  rw [integral_add hi hj,integral_const_mul,integral_const_mul] at H
  linarith [congrArg (fun c => c*g.b) hab]

private theorem minRate (g : BernsteinData) (t : ℝ) (ht : 0 < t) :
    Integrable (fun s : ℝ => min (s/t) 1) g.mu := by
  convert (levy_min g t ht).div_const t using 1
  ext s
  rw [← min_div_div_right ht.le,div_self ht.ne']

private theorem rateLimits (g : BernsteinData) :
    Tendsto (bernsteinRate g) atTop (𝓝 (g.a/2)) ∧
    Tendsto (fun t => t * bernsteinRate g t) (𝓝[>] 0) (𝓝 g.b) := by
  have h1 : Tendsto (fun t => ∫ s, min (s/t) 1 ∂g.mu) atTop (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (μ := g.mu)
      (F := fun t s : ℝ => min (s/t) 1) (f := fun _ => 0) (l := atTop)
      (fun s => min s 1) (Eventually.of_forall fun t => by fun_prop) (by
        filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
        filter_upwards [levy_pos g] with s hs
        rw [Real.norm_of_nonneg (le_min (div_nonneg hs.le (by linarith)) zero_le_one)]
        exact min_le_min (div_le_self hs.le ht) le_rfl) (levy_min g 1 one_pos)
      (.of_forall fun s => by
        have he : Tendsto (fun t : ℝ => s/t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
        simpa using he.min (tendsto_const_nhds (x := (1:ℝ))))
    simpa using h
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h2 : Tendsto (fun t => ∫ s, min s t ∂g.mu) (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (μ := g.mu)
      (F := fun t s : ℝ => min s t) (f := fun _ => 0) (l := 𝓝[>] 0)
      (fun s => min s 1) (Eventually.of_forall fun t => by fun_prop) (by
        filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht'
        filter_upwards [levy_pos g] with s hs
        rw [Real.norm_of_nonneg (le_min hs.le ht'.1.le)]
        exact min_le_min le_rfl ht'.2.le) (levy_min g 1 one_pos) (by
          filter_upwards [levy_pos g] with s hs
          simpa [min_eq_right hs.le] using (tendsto_const_nhds (x := s)).min ht)
    simpa using h
  constructor
  · simpa [bernsteinRate] using! ((tendsto_const_nhds (x := g.a/2)).add
      ((tendsto_const_nhds (x := g.b)).div_atTop tendsto_id)).add h1
  · have H := (((tendsto_const_nhds (x := g.a/2)).mul ht).add (tendsto_const_nhds (x := g.b))).add h2
    simp only [mul_zero,zero_add,add_zero] at H
    exact H.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht'; exact (rate_formula g ht').symm)

private def momentFun (μ : Measure ℝ≥0) (n : ℕ) (t : ℝ) (s : ℝ≥0) :=
  (-(s:ℝ))^n * Real.exp (-(s:ℝ) * t)

private theorem momBound (μ : Measure ℝ≥0) (n : ℕ) {t r : ℝ} (hr : 0 < r) (ht : r ≤ t)
    (s : ℝ≥0) : ‖momentFun μ n t s‖ ≤ n.factorial / r^n := by
  have hs : 0 ≤ (s:ℝ) := s.2
  rw [momentFun,norm_mul,norm_pow,norm_neg,Real.norm_of_nonneg hs,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  apply (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht (neg_nonpos.mpr hs)))
    (pow_nonneg hs n)).trans
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) (by positivity),← mul_pow,mul_comm (n.factorial:ℝ)]
  exact (div_le_iff₀ (by positivity : 0 < (n.factorial:ℝ))).mp
    (Real.pow_div_factorial_le_exp _ (mul_nonneg hs hr.le) n)

private theorem momentDeriv (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (n : ℕ) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun x => ∫ s, momentFun μ n x s ∂μ) (∫ s, momentFun μ (n+1) t s ∂μ) t := by
  let r := t/2
  have hr := half_pos ht
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := momentFun μ n) (F' := momentFun μ (n+1)) (μ := μ)
    (bound := fun _ => ((n+1).factorial:ℝ) / r^(n+1)) (Ioi_mem_nhds (half_lt_self ht))
    (Eventually.of_forall fun _ => by fun_prop [momentFun])
    (Integrable.of_bound (by fun_prop [momentFun]) _ (.of_forall (momBound μ n ht le_rfl)))
    (by fun_prop [momentFun])
    (.of_forall fun s x hx => momBound μ (n+1) hr (le_of_lt hx) s)
    (integrable_const _)
    (.of_forall fun s x _ => by
      simpa only [momentFun,pow_succ,mul_one,id,mul_assoc,mul_comm,mul_left_comm] using!
        (((hasDerivAt_id x).const_mul (-(s:ℝ))).exp.const_mul ((-(s:ℝ))^n)))
  exact H.2

private theorem laplaceCM (μ : Measure ℝ≥0) [IsFiniteMeasure μ] {f : ℝ → ℝ}
    (he : ∀ t : ℝ, 0 < t → f t = (complexLaplace μ t).re) : CompletelyMonotone f := by
  have hi (n : ℕ) (t : ℝ) (ht : 0 < t) :
      iteratedDeriv n f t = ∫ s, momentFun μ n t s ∂μ := by
    induction n generalizing t with
    | zero =>
      rw [iteratedDeriv_zero,he _ ht]
      have h := RealKernel.symbol_ofReal (RealKernel.ofMeasure μ) t
      simp [RealKernel.symbol,RealKernel.ofMeasure,RealKernel.value] at h
      rw [complexLaplace,h,Complex.ofReal_re]
      simp [exponential,momentFun]
    | succ n ih =>
      rw [iteratedDeriv_succ,← (momentDeriv μ n t ht).deriv]
      exact Filter.EventuallyEq.deriv_eq (by filter_upwards [Ioi_mem_nhds ht] with x hx; exact ih x hx)
  have hd (n : ℕ) : DifferentiableOn ℝ (iteratedDerivWithin n f (Ioi 0)) (Ioi 0) := by
    apply DifferentiableOn.congr (f := fun x => ∫ s, momentFun μ n x s ∂μ)
      (fun t ht => (momentDeriv μ n t ht).differentiableAt.differentiableWithinAt)
    exact fun t ht => (iteratedDerivWithin_of_isOpen isOpen_Ioi ht).trans (hi n t ht)
  refine ⟨(contDiffOn_iff_continuousOn_differentiableOn_deriv isOpen_Ioi.uniqueDiffOn).mpr
    ⟨fun n _ => (hd n).continuousOn,fun n _ => hd n⟩,?_⟩
  intro n t ht
  rw [hi n t ht,← integral_const_mul]
  apply integral_nonneg
  intro s
  dsimp only [momentFun]
  rw [← mul_assoc,← mul_pow,neg_mul_neg,one_mul]
  positivity

private theorem bddMoment (g : BernsteinData) (h : BddAbove ((fun t => t * bernsteinRate g t) '' Ioi 0)) :
    g.a = 0 ∧ ∃ μ : Measure ℝ≥0, IsFiniteMeasure μ ∧
      ∀ z : ℂ, 0 < z.re → bernsteinValue g z = z * complexLaplace μ z := by
  obtain ⟨M,hM⟩ := h
  have hO : Asymptotics.IsBigO atTop (fun t => t * bernsteinRate g t) (fun _ => (1:ℝ)) := by
    apply Asymptotics.IsBigO.of_bound M
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    have hn : 0 ≤ t * bernsteinRate g t := by
      rw [rate_formula g ht]
      exact add_nonneg (add_nonneg (mul_nonneg (by exact div_nonneg g.a_nonneg zero_le_two) ht.le)
        g.b_nonneg) (integral_nonneg_of_ae ((levy_pos g).mono fun s hs => le_min hs.le ht.le))
    rw [Real.norm_of_nonneg hn,norm_one,mul_one]
    exact hM ⟨t,ht,rfl⟩
  obtain ⟨ha,hi⟩ := bounded_rate_moment g hO
  have : SFinite g.mu := levy_sfinite g
  have : IsFiniteMeasure (momentMeasure g) :=
    windowMix_finite _ _ _ measurable_const measurable_id (by simpa using hi)
  exact ⟨ha,_,inferInstanceAs (IsFiniteMeasure (atom g.b 0 + momentMeasure g)),moment_symbol g ha hi⟩

private theorem fromFactor (g : BernsteinData) {h : ℂ → ℂ} (hh : LaplaceImage h)
    (he : ∀ z : ℂ, 0 < z.re → bernsteinValue g z = z*h z) :
    BddAbove ((fun t => t * bernsteinRate g t) '' Ioi 0) := by
  obtain ⟨μ,c,hμ,hc,hr⟩ := hh
  refine ⟨Real.exp 1 * ∫ s, ‖c s‖ ∂μ, ?_⟩
  rintro _ ⟨t,ht,rfl⟩
  change 0 < t at ht
  have hi : 0 < t⁻¹ := inv_pos.mpr ht
  let z := ((t⁻¹:ℝ):ℂ)
  have hz : 0 < z.re := hi
  have hb : ‖h z‖ ≤ ∫ s, ‖c s‖ ∂μ := by
    rw [(hr _ hz).2]
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono (hr _ hz).1.norm hc.norm
    intro s
    dsimp only
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_complexExp hz.le s.2)
  have H := (bernstein_rate_bounds g t ht z hz).1.trans (Complex.re_le_norm _)
  rw [he _ hz,norm_mul,show z.re = t⁻¹ from rfl,show ‖z‖ = t⁻¹ from Complex.norm_of_nonneg hi.le,
    mul_inv_cancel₀ ht.ne',one_mul,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at H
  calc
    t * bernsteinRate g t ≤ t * (Real.exp 1 * (t⁻¹ * ‖h z‖)) := mul_le_mul_of_nonneg_left H ht.le
    _ = Real.exp 1 * ‖h z‖ := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le

end PrescribedRate
open PrescribedRate
open QAlgorithms.Papers.Independent.Renew46.P11 (LaplaceImage CompletelyMonotone)
theorem solution (r : ℝ → ℝ) (hr : ∀ t, 0 < t → 0 < r t) :
    ((∃ g : BernsteinData, NonzeroBernstein g ∧ ∀ t, 0 < t → r t = bernsteinRate g t) ↔
      (∀ t, 0 < t → 0 < t * r t) ∧ MonotoneOn (fun t => t * r t) (Ioi 0) ∧
        ConcaveOn ℝ (Ioi 0) (fun t => t * r t)) ∧
    ∀ g : BernsteinData, (∀ t, 0 < t → r t = bernsteinRate g t) →
      ContinuousOn r (Ioi 0) ∧ AntitoneOn r (Ioi 0) ∧ Tendsto r atTop (𝓝 (g.a / 2)) ∧
      Tendsto (fun t => t * r t) (𝓝[>] 0) (𝓝 g.b) ∧
      (BddAbove ((fun t => t * r t) '' Ioi 0) ↔ g.a = 0 ∧ ∃ h : ℂ → ℂ,
        LaplaceImage h ∧ ∀ z : ℂ, 0 < z.re → bernsteinValue g z = z * h z) ∧
      (∀ h : ℂ → ℂ, LaplaceImage h →
        (∀ z : ℂ, 0 < z.re → bernsteinValue g z = z * h z) →
        CompletelyMonotone (fun t : ℝ => (h (t : ℂ)).re)) := by
  constructor
  · constructor
    · rintro ⟨g,hg,he⟩
      exact ⟨fun t ht => mul_pos ht (hr t ht),shape g r he⟩
    · rintro ⟨_,hm,hc⟩
      obtain ⟨g,he,_⟩ := prescribed_rate.{0} r hr hm hc
      refine ⟨g,⟨1,one_pos,?_⟩,he⟩
      have h := hr 1 one_pos
      rw [he 1 one_pos] at h
      have H := (bernstein_rate_bounds g 1 one_pos (↑(1:ℝ)) (by simp)).1
      exact fun e => by rw [e] at H; simp at H; exact (not_le_of_gt (by positivity)) H
  intro g he
  have ht := shape g r he
  have E : (fun t => t*r t) '' Ioi 0 = (fun t => t*bernsteinRate g t) '' Ioi 0 :=
    Set.image_congr (fun t h => by rw [he t h])
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · apply ((ht.2.continuousOn isOpen_Ioi).div continuousOn_id (fun x hx => ne_of_gt hx)).congr
    intro x hx
    exact (mul_div_cancel_left₀ (r x) (ne_of_gt hx)).symm
  · intro x hx y hy h
    rw [he x hx,he y hy,bernsteinRate,bernsteinRate]
    refine add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_left g.b_nonneg hx h))
      (integral_mono_ae (minRate g y hy) (minRate g x hx) ?_)
    filter_upwards [levy_pos g] with s hs
    exact min_le_min (div_le_div_of_nonneg_left hs.le hx h) le_rfl
  · exact (rateLimits g).1.congr' ((eventually_gt_atTop (0:ℝ)).mono fun t ht => (he _ ht).symm)
  · apply (rateLimits g).2.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [he _ ht]
  · rw [E]
    constructor
    · intro h
      obtain ⟨ha,μ,hμ,hf⟩ := bddMoment g h
      refine ⟨ha,complexLaplace μ,⟨μ,fun _ => 1,hμ,integrable_const _,fun z hz => ?_⟩,hf⟩
      simpa only [mul_one,complexLaplace,complexExponential,and_true] using!
        (show Integrable (complexExponential z) μ ∧ complexLaplace μ z = complexLaplace μ z from
          ⟨complexExp_int μ hz.le,rfl⟩)
    · rintro ⟨_,f,hf,h⟩
      exact fromFactor g hf h
  · intro f hf h
    obtain ⟨_,μ,hμ,hf'⟩ := bddMoment g (fromFactor g hf h)
    apply laplaceCM μ
    intro t ht
    exact congrArg Complex.re (mul_left_cancel₀ (show (t:ℂ) ≠ 0 by exact_mod_cast ht.ne')
      ((h t ht).symm.trans (hf' t ht)))
end
