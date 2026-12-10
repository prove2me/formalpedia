-- Prove2me | Definitions.hex_b6.hex_f8.Def_PropK4_01
-- name    : PropK4_01
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T13:45:51.227701+00:00
-- url     : https://prove2.me/theorems/b6f86046-f2df-5446-a75b-8204bc37a23f
-- title:
--   Gaussian propeller closure chunk 1 (wave3 propeller-children)
-- statement:
--   Chunk 1 of the upstream OAI GaussianPropeller proof closure (topo-ordered units), rewritten to import platform Definitions.Def_GaussianPropeller and prior PropK4 chunks; supports HeilmanPropeller case_k4_strict/lemma_2_1/lemma_7_1/case_k3_equality.
-- source:
--   Ported wave2 propeller-612 sandbox (v4.33.1), upstream openai-math GaussianPropeller.

import Mathlib
import Definitions.hex_e2.hex_3a.Def_PropK4_00

-- ===== ConeConcavity =====
section ConeConcavitySec

namespace OAI

universe uX uι uκ

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open scoped RealInnerProductSpace
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
open Filter
open scoped Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
open scoped RealInnerProductSpace
open Set Filter
open scoped Topology RealInnerProductSpace
open scoped NNReal
open Set Filter
open scoped Topology RealInnerProductSpace NNReal

namespace GaussianPropeller.EhrhardCone
open GaussianPropeller.Quantile GaussianPropeller.EhrhardSmooth
variable {ι : Type uι} {κ : Type uκ} [Fintype ι] [Fintype κ] [Nonempty κ]
local notation "E" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian E

def cone (v : κ → E) : Set E := {y | ∀ i, 0 ≤ ⟪v i,y⟫}
def shifted (v : κ → E) (x : E) : Set E := {y | x+y ∈ cone v}
noncomputable def prob (v : κ → E) (x : E) : ℝ := (γ).real (shifted v x)

omit [Nonempty κ] in
lemma measurableSet_shifted [Nonempty κ] (v : κ → E) (x : E) : MeasurableSet (shifted v x) := by
  change MeasurableSet {y : E | ∀ i, 0 ≤ ⟪v i,x+y⟫}
  simpa only [ofPred_forall] using MeasurableSet.iInter (fun i =>
    measurableSet_le (measurable_const : Measurable (fun _ : E => (0:ℝ)))
      (show Measurable (fun y : E => ⟪v i,x+y⟫) by fun_prop))

lemma gaussian_open_pos {U : Set E} (hU : IsOpen U) (hne : U.Nonempty) : 0 < γ U := by
  have hac : (volume : Measure E) ≪ γ := by
    rw [Translation.stdGaussian_density]
    exact withDensity_absolutelyContinuous' Translation.measurable_stdDensity.ennreal_ofReal.aemeasurable
      (ae_of_all _ (fun x => ne_of_gt (ENNReal.ofReal_pos.mpr (Translation.stdDensity_pos x))))
  by_contra! hz
  have heq : γ U = 0 := le_antisymm hz bot_le
  exact ne_of_gt (hU.measure_pos volume hne) (hac heq)

lemma prob_mem (v : κ → E) (e : E) (he : ∀ i, 0 < ⟪v i,e⟫) (x : E) :
    prob v x ∈ Ioo (0:ℝ) 1 := by
  let U : Set E := {y | ∀ i, 0 < ⟪v i,x+y⟫}
  have hU : IsOpen U := by
    simpa only [U, ofPred_forall] using isOpen_iInter_of_finite (fun i =>
      isOpen_lt (continuous_const : Continuous (fun _ : E => (0:ℝ)))
        (show Continuous (fun y : E => ⟪v i,x+y⟫) by fun_prop))
  have hn : U.Nonempty := ⟨e-x, by simpa only [U, mem_ofPred_eq, show x+(e-x)=e by abel] using he⟩
  have hs : U ⊆ shifted v x := fun y hy i => (hy i).le
  have hp : 0 < (γ).real (shifted v x) := ENNReal.toReal_pos
    (ne_of_gt ((gaussian_open_pos hU hn).trans_le (measure_mono hs))) (measure_ne_top _ _)
  obtain ⟨i⟩ := ‹Nonempty κ›
  have hv : v i ≠ 0 := by intro hh; simpa only [hh, inner_zero_left, lt_self_iff_false] using he i
  let V : Set E := {y | ⟪v i,x+y⟫ < 0}
  have hV : IsOpen V := isOpen_lt (by fun_prop) continuous_const
  have hnV : V.Nonempty := by
    refine ⟨-v i-x,?_⟩
    change ⟪v i,x+(-v i-x)⟫ < 0
    rw [show x+(-v i-x)= -v i by abel, inner_neg_right]
    exact neg_neg_of_pos (real_inner_self_pos.mpr hv)
  have hsV : V ⊆ (shifted v x)ᶜ := by
    intro y hy hz
    exact (not_lt_of_ge (hz i)) hy
  have hc : 0 < (γ).real (shifted v x)ᶜ := ENNReal.toReal_pos
    (ne_of_gt ((gaussian_open_pos hV hnV).trans_le (measure_mono hsV))) (measure_ne_top _ _)
  rw [probReal_compl_eq_one_sub (measurableSet_shifted v x)] at hc
  exact ⟨hp, by change (γ).real (shifted v x) < 1; linarith only [hc]⟩

lemma gaussian_hyperplane_null (z : E) (hz : z ≠ 0) (c : ℝ) :
    γ {x | ⟪z,x⟫ = c} = 0 := by
  let L : StrongDual ℝ E := innerSL ℝ z
  have hL : L ≠ 0 := by
    intro heq
    have hx : ⟪z,z⟫ = 0 := by
      have h := DFunLike.congr_fun heq z
      simpa [L] using h
    exact hz (inner_self_eq_zero.mp hx)
  have hv : (variance L γ).toNNReal ≠ 0 := by
    rw [variance_dual_stdGaussian]
    exact ne_of_gt (Real.toNNReal_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hL)))
  have instN : NullSingletonClass (gaussianReal (∫ x, L x ∂γ) (variance L γ).toNNReal) :=
    nullSingletonClass_gaussianReal hv
  have h := congrArg (fun μ : Measure ℝ => μ {c}) (IsGaussian.map_eq_gaussianReal (μ := γ) L)
  rw [Measure.map_apply L.continuous.measurable (measurableSet_singleton c), measure_singleton] at h
  exact h

omit [Nonempty κ] in
lemma ae_no_boundary [Nonempty κ] (v : κ → E) (hv : ∀ i, v i ≠ 0) (x : E) :
    ∀ᵐ y ∂γ, ∀ i, ⟪v i,x+y⟫ ≠ 0 := by
  apply ae_all_iff.mpr
  intro i
  have hh := gaussian_hyperplane_null (v i) (hv i) (-⟪v i,x⟫)
  have hh' : ∀ᵐ y ∂γ, ⟪v i,y⟫ ≠ -⟪v i,x⟫ := by
    rw [ae_iff]
    simpa only [not_not] using hh
  filter_upwards [hh'] with y hy
  rw [inner_add_right]
  intro hzero
  apply hy
  linarith only [hzero]

lemma cdf_softmin_limit (v : κ → E) (y : E) (hy : ∀ i, ⟪v i,y⟫ ≠ 0) :
    Tendsto (fun n : ℕ => Φ (SoftMin.value (fun i => (n:ℝ) • v i) y)) atTop
      (𝓝 ((cone v).indicator (fun _ => (1:ℝ)) y)) := by
  classical
  by_cases hmem : y ∈ cone v
  · rw [Set.indicator_of_mem hmem]
    exact tendsto_Φ_atTop.comp (SoftMin.value_tendsto_atTop v y
      (fun i => lt_of_le_of_ne (hmem i) (Ne.symm (hy i))))
  · rw [Set.indicator_of_notMem hmem]
    simp only [cone, mem_ofPred_eq, not_forall, not_le] at hmem
    obtain ⟨i,hi⟩ := hmem
    exact tendsto_Φ_atBot.comp (SoftMin.value_tendsto_atBot v y i hi)

lemma prob_limit (v : κ → E) (hv : ∀ i, v i ≠ 0) (x : E) :
    Tendsto (fun n : ℕ => HeatConvolution.heat
      (fun y => Φ (SoftMin.value (fun i => (n:ℝ) • v i) y)) 1 x) atTop (𝓝 (prob v x)) := by
  classical
  have hlim := tendsto_integral_of_dominated_convergence (μ := γ) (bound := fun _ : E => (1:ℝ))
    (F := fun n : ℕ => fun y : E => Φ (SoftMin.value (fun i => (n:ℝ) • v i) (x+y)))
    (f := fun y : E => (cone v).indicator (fun _ => (1:ℝ)) (x+y)) ?_ (integrable_const _) ?_ ?_
  · convert hlim using 1
    · funext n; simp only [HeatConvolution.heat, Real.sqrt_one, one_smul]
    · rw [show (fun y : E => (cone v).indicator (fun _ => (1:ℝ)) (x+y)) =
        (shifted v x).indicator (fun _ => (1:ℝ)) by
          funext y; rfl]
      rw [integral_indicator (measurableSet_shifted v x), setIntegral_const]
      simp only [prob, smul_eq_mul, mul_one]
  · intro n
    have hc : Continuous (SoftMin.value (fun i => (n:ℝ) • v i)) :=
      continuous_iff_continuousAt.mpr (fun y => (SoftMin.value_fderiv _ y).continuousAt)
    exact (continuous_Φ.comp (hc.comp (continuous_const.add continuous_id))).aestronglyMeasurable
  · intro n
    exact ae_of_all _ (fun y => SmoothCDF.cdf_bound _ _)
  · filter_upwards [ae_no_boundary v hv x] with y hy
    exact cdf_softmin_limit v (x+y) hy

lemma quantile_prob_concave (v : κ → E) (e : E) (he : ∀ i, 0 < ⟪v i,e⟫) :
    ConcaveOn ℝ univ (fun x => q (prob v x)) := by
  have hv : ∀ i, v i ≠ 0 := by
    intro i hi; simpa only [hi, inner_zero_left, lt_self_iff_false] using he i
  have hc (n : ℕ) : ConcaveOn ℝ univ (qheat (SoftMin.value (fun i => (n:ℝ) • v i)) 1) := by
    let w : κ → E := fun i => (n:ℝ) • v i
    let L : ℝ≥0 := ∑ i, ‖w i‖₊
    have hL (i : κ) : ‖w i‖ ≤ L := by
      exact_mod_cast (Finset.single_le_sum (f := fun j => ‖w j‖₊) (fun j _ => bot_le) (Finset.mem_univ i))
    exact qheat_concave (SoftMin.value_fderiv w) (SoftMin.grad_fderiv w)
      (SoftMin.continuous_hess w) (SoftMin.grad_bound w hL)
      (SoftMin.hess_bound w L.coe_nonneg hL) (SoftMin.value_concave w) (by norm_num)
  have ht (x : E) : Tendsto (fun n : ℕ => qheat (SoftMin.value (fun i => (n:ℝ) • v i)) 1 x)
      atTop (𝓝 (q (prob v x))) := (continuousAt_q (prob_mem v e he x)).tendsto.comp (prob_limit v hv x)
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  exact le_of_tendsto_of_tendsto ((ht x).const_smul a |>.add ((ht y).const_smul b))
    (ht (a•x+b•y)) (Filter.Eventually.of_forall (fun n => (hc n).2 (mem_univ x) (mem_univ y) ha hb hab))

end GaussianPropeller.EhrhardCone

namespace GaussianPropeller.Quantile

lemma Φ_eq_gaussianReal (a : ℝ) : Φ a = (gaussianReal 0 1).real (Iic a) := by
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 (by norm_num : (1:NNReal) ≠ 0),
    ENNReal.toReal_ofReal (integral_nonneg (fun x => gaussianPDFReal_nonneg 0 1 x))]
  unfold Φ
  congr 1
  funext x
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, φ]

lemma integrable_mul_φ : Integrable (fun x : ℝ => x*φ x) := by
  have hi := (integrable_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)).const_mul
    ((Real.sqrt (2*Real.pi))⁻¹)
  convert hi using 1
  funext x
  simp only [φ]
  rw [show -x^2/2 = -(1/2:ℝ)*x^2 by ring]
  ring

lemma tendsto_φ_atBot : Tendsto φ atBot (𝓝 0) := by
  have htop : Tendsto (fun x : ℝ => Real.exp (-(1/2:ℝ)*x^2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (by norm_num : (-(1/2:ℝ)) < 0))
  have ht : Tendsto (fun x : ℝ => Real.exp (-(1/2:ℝ)*x^2)) atBot (𝓝 0) := by
    simpa only [Function.comp_def, neg_sq] using htop.comp tendsto_neg_atBot_atTop
  convert ht.const_mul ((Real.sqrt (2*Real.pi))⁻¹) using 1
  · funext x; unfold φ; congr 2; ring
  · simp only [mul_zero]

lemma left_first_moment (a : ℝ) : ∫ x in Iic a, x*φ x = -φ a := by
  have hd (x : ℝ) : HasDerivAt (fun x => -φ x) (x*φ x) x := by
    refine ((hasDerivAt_φ x).neg).congr_deriv ?_
    simp
  simpa only [neg_zero, sub_zero, Pi.neg_apply] using integral_Iic_of_hasDerivAt_of_tendsto
    (continuous_φ.neg.continuousWithinAt) (fun x _ => hd x)
    integrable_mul_φ.integrableOn (tendsto_φ_atBot.neg)

lemma integral_positive_cdf (a : ℝ) :
    ∫ x : ℝ, max (a-x) 0 ∂gaussianReal 0 1 = a*Φ a+φ a := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal) ≠ 0)]
  simp only [show ∀ x : ℝ, gaussianPDFReal 0 1 x = φ x by
    intro x; simp only [gaussianPDFReal, φ, NNReal.coe_one, mul_one, sub_zero], smul_eq_mul]
  have heq : ∫ x : ℝ, φ x * max (a-x) 0 = ∫ x in Iic a, (a-x)*φ x := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Iic a)]
    · exact setIntegral_congr_fun measurableSet_Iic (fun x hx => by
        rw [max_eq_left (sub_nonneg.mpr hx)]; ring)
    · intro x hx
      simp only [mem_Iic, not_le] at hx
      rw [max_eq_right (sub_nonpos.mpr hx.le), mul_zero]
  rw [heq]
  simp_rw [sub_mul]
  rw [integral_sub (integrable_φ.const_mul a).integrableOn integrable_mul_φ.integrableOn,
    integral_const_mul, left_first_moment]
  simp only [Φ, sub_neg_eq_add]

lemma tail_integrable {X : Type uX} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hi : Integrable f μ) (hn : 0 ≤ᵐ[μ] f) :
    IntegrableOn (fun t : ℝ => μ.real {x | t ≤ f x}) (Ioi 0) := by
  apply integrable_toReal_of_lintegral_ne_top
  · exact (show Antitone (fun t : ℝ => μ {x | t ≤ f x}) from
      fun _ _ hst => measure_mono (fun _ h => hst.trans h)).measurable.aemeasurable
  · rw [← lintegral_eq_lintegral_meas_le μ hn hi.aemeasurable]
    exact hi.lintegral_lt_top.ne

lemma integral_cdf_tail (a c : ℝ) (hc : 0 < c) :
    IntegrableOn (fun u : ℝ => Φ (a-c*u)) (Ioi 0) ∧
    (∫ u in Ioi (0:ℝ), Φ (a-c*u)) = (a*Φ a+φ a)/c := by
  let f : ℝ → ℝ := fun x => max (a-x) 0 / c
  have hf : Integrable f (gaussianReal 0 1) := by
    exact (((integrable_const a).sub (IsGaussian.integrable_id (μ := gaussianReal 0 1))).sup
      (integrable_const 0)).div_const c
  have hn : 0 ≤ᵐ[gaussianReal 0 1] f := ae_of_all _ (fun x => div_nonneg (le_max_right _ _) hc.le)
  have heq (u : ℝ) (hu : 0 < u) : (gaussianReal 0 1).real {x | u ≤ f x} = Φ (a-c*u) := by
    rw [Φ_eq_gaussianReal]
    congr 1
    ext x
    simp only [mem_ofPred_eq, mem_Iic, f, le_div_iff₀ hc, le_max_iff]
    have hh : ¬ u*c ≤ 0 := not_le.mpr (mul_pos hu hc)
    simp only [hh, or_false]
    constructor <;> intro h <;> nlinarith only [h]
  have hi : IntegrableOn (fun u : ℝ => Φ (a-c*u)) (Ioi 0) :=
    (tail_integrable hf hn).congr (ae_restrict_of_forall_mem measurableSet_Ioi (fun u hu => heq u hu))
  refine ⟨hi,?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi heq,
    ← hf.integral_eq_integral_meas_le hn]
  rw [show f = fun x => max (a-x) 0 / c from rfl, integral_div, integral_positive_cdf]

end GaussianPropeller.Quantile

namespace GaussianPropeller.EhrhardCone
open GaussianPropeller.Quantile
variable {ι : Type uι} {κ : Type uκ} [Fintype ι] [Fintype κ] [Nonempty κ]
local notation "E" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian E

lemma measurableSet_cone (v : κ → E) : MeasurableSet (cone v) := by
  simpa only [shifted, zero_add, ofPred_mem_eq] using measurableSet_shifted v 0

omit [Fintype κ] [Nonempty κ] in
lemma prob_zero [Fintype κ] [Nonempty κ] (v : κ → E) : prob v 0 = (γ).real (cone v) := by
  simp only [prob, shifted, zero_add, ofPred_mem_eq]

lemma prob_line_deriv (v : κ → E) (h : E) :
    HasDerivAt (fun u : ℝ => prob v (-u • h))
      (-⟪h, ∫ x in cone v, x ∂γ⟫) 0 := by
  have heq (u : ℝ) : prob v (-u • h) =
      ((γ).map (fun x => x-u•h)).real (cone v) := by
    unfold prob
    rw [measureReal_def, measureReal_def, Measure.map_apply (by fun_prop) (measurableSet_cone v)]
    apply congrArg ENNReal.toReal
    apply congrArg γ
    ext x
    change (-u•h+x ∈ cone v) ↔ (x-u•h ∈ cone v)
    rw [show -u•h+x = x-u•h by simp only [neg_smul, sub_eq_add_neg, add_comm]]
  simp_rw [heq]
  exact Translation.translation_derivative h (cone v) (measurableSet_cone v)

lemma prob_tangent (v : κ → E) (e : E) (he : ∀ i, 0 < ⟪v i,e⟫) (h : E) (u : ℝ) :
    prob v (-u • h) ≤ Φ (q (prob v 0)-
      (⟪h, ∫ x in cone v, x ∂γ⟫ / φ (q (prob v 0)))*u) := by
  have hc : ConcaveOn ℝ univ (fun t : ℝ => q (prob v (-t•h))) := by
    refine ⟨convex_univ,?_⟩
    intro s _ t _ a b ha hb hab
    have hh := (quantile_prob_concave v e he).2 (mem_univ (-s•h)) (mem_univ (-t•h)) ha hb hab
    change a * q (prob v (-s•h))+b * q (prob v (-t•h)) ≤ q (prob v (-(a*s+b*t)•h))
    rw [show -(a*s+b*t)•h = a•(-s•h)+b•(-t•h) by module]
    exact hh
  have hd := (hasDerivAt_q (prob_mem v e he (-(0:ℝ)•h))).comp (0:ℝ) (prob_line_deriv v h)
  simp only [neg_zero, zero_smul] at hd
  have ht := concave_le_tangent hc (mem_univ 0) (mem_univ u) hd
  simp only [neg_zero, zero_smul, sub_zero] at ht
  have ht' : q (prob v (-u•h)) ≤ q (prob v 0)-
      (⟪h, ∫ x in cone v, x ∂γ⟫ / φ (q (prob v 0)))*u := by
    calc
      _ ≤ q (prob v 0) + (φ (q (prob v 0)))⁻¹ * (-⟪h, ∫ x in cone v, x ∂γ⟫) * u := ht
      _ = _ := by ring
  have hh := strictMono_Φ.monotone ht'
  rwa [Φ_q (prob_mem v e he (-u•h))] at hh

lemma integral_prob_upper (v : κ → E) (e : E) (he : ∀ i, 0 < ⟪v i,e⟫)
    (h : E) (hβ : 0 < ⟪h, ∫ x in cone v, x ∂γ⟫) :
    (∫ u in Ioi (0:ℝ), prob v (-u • h)) ≤
      φ (q (prob v 0)) * (q (prob v 0)*prob v 0+φ (q (prob v 0))) /
      ⟪h, ∫ x in cone v, x ∂γ⟫ := by
  let a := q (prob v 0)
  let c := ⟪h, ∫ x in cone v, x ∂γ⟫ / φ a
  have hc : 0 < c := div_pos hβ (φ_pos a)
  calc
    _ ≤ ∫ u in Ioi (0:ℝ), Φ (a-c*u) := integral_mono_of_nonneg
      (ae_of_all (volume.restrict (Ioi (0:ℝ))) (fun u => measureReal_nonneg))
      (integral_cdf_tail a c hc).1
      (ae_of_all _ (prob_tangent v e he h))
    _ = (a*Φ a+φ a)/c := (integral_cdf_tail a c hc).2
    _ = _ := by
      dsimp [a,c]
      rw [Φ_q (prob_mem v e he 0)]
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
      ring

end GaussianPropeller.EhrhardCone

end OAI
end ConeConcavitySec

-- ===== ConeReduction =====
section ConeReductionSec

namespace OAI

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open scoped RealInnerProductSpace
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
open Filter
open scoped Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
open scoped RealInnerProductSpace
open Set Filter
open scoped Topology RealInnerProductSpace
open scoped NNReal
open Set Filter
open scoped Topology RealInnerProductSpace NNReal

namespace GaussianPropeller.Reduction
open Set GaussianPropeller.Quantile
open scoped RealInnerProductSpace
variable {d k : ℕ} [NeZero k]

omit [NeZero k] in
lemma difference_cone_eq [NeZero k] (z : Fin k → Space d) (i : Fin k) :
    EhrhardCone.cone (fun j : {j : Fin k // j ≠ i} => z i-z j) = closedCell z i := by
  ext x
  constructor
  · intro hx j
    by_cases hji : j = i
    · subst j; rfl
    · have hh := hx ⟨j,hji⟩
      simp only [inner_sub_left] at hh
      linarith only [hh]
  · intro hx j
    change 0 ≤ ⟪z i-z j,x⟫
    rw [inner_sub_left]
    exact sub_nonneg.mpr (hx j)

omit [NeZero k] in
lemma gap_event_eq [NeZero k] (hk : 2 ≤ k) (z : Fin k → Space d) (i : Fin k)
    (h : Space d) (hh : ∀ j, j ≠ i → ⟪h,z i-z j⟫ = 1) {u : ℝ} (hu : 0 < u) :
    {x | u ≤ max (⟪z i,x⟫ - omittedMax hk z i x) 0} =
      EhrhardCone.shifted (fun j : {j : Fin k // j ≠ i} => z i-z j) (-u•h) := by
  classical
  ext x
  have hpair (j : {j : Fin k // j ≠ i}) : ⟪z i-z j,-u•h+x⟫ = -u+(⟪z i,x⟫-⟪z j,x⟫) := by
    have hcomm : ⟪z i-z j,h⟫=1 := (real_inner_comm _ _).trans (hh j j.property)
    rw [inner_add_right, inner_smul_right, hcomm, mul_one, inner_sub_left]
  change (u ≤ max (⟪z i,x⟫ - omittedMax hk z i x) 0) ↔
    ∀ j : {j : Fin k // j ≠ i}, 0 ≤ ⟪z i-z j,-u•h+x⟫
  simp only [le_max_iff, not_le.mpr hu, or_false, hpair]
  constructor
  · intro hx j
    have hm := Finset.le_sup' (fun j => ⟪z j,x⟫)
      (Finset.mem_erase.mpr ⟨j.property,Finset.mem_univ _⟩)
    change ⟪z j,x⟫ ≤ omittedMax hk z i x at hm
    linarith only [hx,hm]
  · intro hx
    have hm : omittedMax hk z i x ≤ ⟪z i,x⟫-u := by
      apply Finset.sup'_le
      intro j hj
      have hj' := hx ⟨j, Finset.ne_of_mem_erase hj⟩
      linarith only [hj']
    linarith only [hm]

lemma minimal_loss_upper (hk : 2 ≤ k) {A : Fin k → Set (Space d)}
    (hA : MinimalOptimal A) (hpos : 0 < value A)
    (hall : ∀ j, gaussian d (A j) ≠ 0) (i : Fin k) :
    (∫ x, max (⟪centroid (A i),x⟫ -
      omittedMax hk (fun j => centroid (A j)) i x) 0 ∂gaussian d) ≤
      ((k:ℝ)/((k:ℝ)-1)) * φ (q ((gaussian d).real (A i))) *
      (q ((gaussian d).real (A i)) * (gaussian d).real (A i)+φ (q ((gaussian d).real (A i)))) := by
  classical
  let : IsProbabilityMeasure (gaussian d) := inferInstanceAs (IsProbabilityMeasure (stdGaussian (Space d)))
  let z : Fin k → Space d := fun j => centroid (A j)
  let v : {j : Fin k // j ≠ i} → Space d := fun j => z i-z j
  have : Nonempty {j : Fin k // j ≠ i} := by
    obtain ⟨j,hj⟩ := erase_univ_nonempty hk i
    exact ⟨j,Finset.ne_of_mem_erase hj⟩
  have hneg : Pairwise (fun j l => ⟪z j,z l⟫ < 0) := fun j l hjl =>
    negative_inner_of_minimal hA hjl (hall j) (hall l)
  have hz : ∑ j, z j = 0 := sum_centroid_eq_zero hA.1.1
  obtain ⟨h,_,hh,hpair⟩ := Gram.exists_translation z hneg hz i
  simp only [Fintype.card_fin] at hpair
  have hcone : EhrhardCone.cone v = closedCell z i := difference_cone_eq z i
  have hae : A i =ᵐ[gaussian d] EhrhardCone.cone v := by
    rw [hcone]; exact active_eq_closedCell_ae hA hpos (hall i)
  have hcentroid : (∫ x in EhrhardCone.cone v, x ∂gaussian d) = z i :=
    setIntegral_congr_set hae.symm
  have hp : EhrhardCone.prob v 0 = (gaussian d).real (A i) := by
    rw [EhrhardCone.prob_zero]
    exact congrArg ENNReal.toReal (measure_congr hae.symm)
  have he (j : {j : Fin k // j ≠ i}) : 0 < ⟪v j,z i⟫ := by
    dsimp [v]
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
    have hn := hneg j.property
    nlinarith only [hn, sq_nonneg ‖z i‖]
  have hk0 : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk1 : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hβ : 0 < ⟪h, ∫ x in EhrhardCone.cone v, x ∂stdGaussian (Space d)⟫ := by
    change 0 < ⟪h, ∫ x in EhrhardCone.cone v, x ∂gaussian d⟫
    rw [hcentroid,hpair]
    exact div_pos (by linarith) hk0
  have hup := EhrhardCone.integral_prob_upper v (z i) he h hβ
  change (∫ u in Ioi (0:ℝ), EhrhardCone.prob v (-u•h)) ≤ _ at hup
  change _ ≤ φ (q (EhrhardCone.prob v 0)) *
    (q (EhrhardCone.prob v 0)*EhrhardCone.prob v 0+φ (q (EhrhardCone.prob v 0))) /
      ⟪h, ∫ x in EhrhardCone.cone v, x ∂gaussian d⟫ at hup
  rw [hp,hcentroid,hpair] at hup
  have hfi : Integrable (fun x => max (⟪z i,x⟫-omittedMax hk z i x) 0) (gaussian d) :=
    ((Integrable.const_inner _ (integrable_id_gaussian d)).sub
      (omittedMax_integrable hk z hz i)).sup (integrable_const 0)
  rw [hfi.integral_eq_integral_meas_le (ae_of_all _ (fun x => le_max_right _ _))]
  have heq : (∫ u in Ioi (0:ℝ), (gaussian d).real {x | u ≤ max (⟪z i,x⟫-omittedMax hk z i x) 0}) =
      ∫ u in Ioi (0:ℝ), EhrhardCone.prob v (-u•h) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    change (gaussian d).real {x | u ≤ max (⟪z i,x⟫-omittedMax hk z i x) 0} = _
    rw [gap_event_eq hk z i h hh hu]
    rfl
  change (∫ u in Ioi (0:ℝ), (gaussian d).real {x | u ≤ max (⟪z i,x⟫-omittedMax hk z i x) 0}) ≤ _
  rw [heq]
  convert hup using 1
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

end GaussianPropeller.Reduction

end OAI
end ConeReductionSec

-- ===== OneCell =====
section OneCellSec

namespace OAI

universe uE

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open scoped RealInnerProductSpace
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
open Filter
open scoped Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
open scoped RealInnerProductSpace
open Set Filter
open scoped Topology RealInnerProductSpace
open scoped NNReal
open Set Filter
open scoped Topology RealInnerProductSpace NNReal

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace

namespace GaussianPropeller.OneCell

lemma nonneg_of_deriv_nonneg (f f' : ℝ → ℝ) (hf : Continuous f)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hpos : ∀ x, 0 ≤ x → 0 ≤ f' x)
    (h0 : 0 ≤ f 0) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm : MonotoneOn f (Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    hf.continuousOn (fun x _ => (hd x).hasDerivWithinAt)
    (fun x hx => hpos x (interior_subset hx))
  exact h0.trans (hm (by simp) hx hx)

lemma exp_neg_le_quadratic {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1-x+x^2/2 := by
  have h := nonneg_of_deriv_nonneg
    (fun x => (1-x+x^2/2)-Real.exp (-x)) (fun x => -1+x+Real.exp (-x))
    (by fun_prop) (fun x => by convert
      (((hasDerivAt_const x 1).sub (hasDerivAt_id x)).add
        ((hasDerivAt_pow 2 x).div_const 2)).sub ((hasDerivAt_id x).neg.exp) using 1 <;> first | rfl | (solve | ring) | (dsimp; ring))
    (fun x _ => by have hh := Real.add_one_le_exp (-x); linarith)
    (by simp) hx
  linarith

lemma exp_neg_ge_cubic {x : ℝ} (hx : 0 ≤ x) :
    1-x+x^2/2-x^3/6 ≤ Real.exp (-x) := by
  have h := nonneg_of_deriv_nonneg
    (fun x => Real.exp (-x)-(1-x+x^2/2-x^3/6))
    (fun x => -Real.exp (-x)+1-x+x^2/2)
    (by fun_prop) (fun x => by convert
      (((hasDerivAt_id x).neg.exp).sub
        ((((hasDerivAt_const x 1).sub (hasDerivAt_id x)).add
          ((hasDerivAt_pow 2 x).div_const 2)).sub ((hasDerivAt_pow 3 x).div_const 6))) using 1 <;> first | rfl | (solve | ring) | (dsimp; ring))
    (fun x hx => by have hh := exp_neg_le_quadratic hx; linarith)
    (by simp) hx
  linarith

lemma exp_neg_le_quartic {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1-x+x^2/2-x^3/6+x^4/24 := by
  have h := nonneg_of_deriv_nonneg
    (fun x => (1-x+x^2/2-x^3/6+x^4/24)-Real.exp (-x))
    (fun x => -1+x-x^2/2+x^3/6+Real.exp (-x))
    (by fun_prop) (fun x => by convert
      (((((hasDerivAt_const x 1).sub (hasDerivAt_id x)).add
        ((hasDerivAt_pow 2 x).div_const 2)).sub ((hasDerivAt_pow 3 x).div_const 6)).add
          ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_id x).neg.exp) using 1 <;> first | rfl | (solve | ring) | (dsimp; ring))
    (fun x hx => by have hh := exp_neg_ge_cubic hx; linarith)
    (by simp) hx
  linarith

lemma exp_neg_sq_upper (x : ℝ) :
    Real.exp (-x^2/2) ≤ 1-x^2/2+x^4/8-x^6/48+x^8/384 := by
  convert exp_neg_le_quartic (show (0:ℝ) ≤ x^2/2 by positivity) using 1 <;> ring_nf

noncomputable def Q (x : ℝ) : ℝ := x+x^3/2-x^5/24+x^7/240-x^9/2688+x^11/3456
noncomputable def P (x : ℝ) : ℝ := (398943/1000000:ℝ)*Q x-x^2/2
noncomputable def P' (x : ℝ) : ℝ := (398943/1000000:ℝ)*
  (1+3*x^2/2-5*x^4/24+7*x^6/240-9*x^8/2688+11*x^10/3456)-x
noncomputable def P'' (x : ℝ) : ℝ := (398943/1000000:ℝ)*
  (3*x-5*x^3/6+7*x^5/40-3*x^7/112+55*x^9/1728)-1

lemma hasDerivAt_P (x : ℝ) : HasDerivAt P (P' x) x := by
  unfold P P' Q
  convert (((((((hasDerivAt_id x).add ((hasDerivAt_pow 3 x).div_const 2)).sub
    ((hasDerivAt_pow 5 x).div_const 24)).add ((hasDerivAt_pow 7 x).div_const 240)).sub
      ((hasDerivAt_pow 9 x).div_const 2688)).add ((hasDerivAt_pow 11 x).div_const 3456)).const_mul
      (398943/1000000:ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2) using 1 <;> first | rfl | (solve | ring)

lemma hasDerivAt_P' (x : ℝ) : HasDerivAt P' (P'' x) x := by
  unfold P' P''
  convert (((((((hasDerivAt_const x 1).add (((hasDerivAt_pow 2 x).const_mul 3).div_const 2)).sub
    (((hasDerivAt_pow 4 x).const_mul 5).div_const 24)).add (((hasDerivAt_pow 6 x).const_mul 7).div_const 240)).sub
      (((hasDerivAt_pow 8 x).const_mul 9).div_const 2688)).add (((hasDerivAt_pow 10 x).const_mul 11).div_const 3456)).const_mul
      (398943/1000000:ℝ)).sub (hasDerivAt_id x) using 1 <;> first | rfl | (solve | ring)

lemma P''_nonpos {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : P'' x ≤ 0 := by
  have hx2 : x^2 ≤ 1 := pow_le_one₀ hx.1 hx.2
  have hx5 : x^5 ≤ 1 := pow_le_one₀ hx.1 hx.2
  have hx7 : 0 ≤ x^7 := pow_nonneg hx.1 _
  have hx9 : x^9 ≤ 1 := pow_le_one₀ hx.1 hx.2
  have hf : 0 ≤ (1-x)*(13-5*x-5*x^2) := mul_nonneg (by linarith [hx.2]) (by linarith only [hx.2,hx2])
  have ha : 3*x-5*x^3/6 ≤ 13/6 := by nlinarith only [hf]
  unfold P''
  linarith only [ha,hx5,hx7,hx9]

lemma concaveOn_P : ConcaveOn ℝ (Icc (0:ℝ) 1) P :=
  concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 1)
    (by unfold P Q; fun_prop) (fun x _ => (hasDerivAt_P x).hasDerivWithinAt)
    (fun x _ => (hasDerivAt_P' x).hasDerivWithinAt)
    (fun x hx => P''_nonpos (interior_subset hx))

lemma P_global_upper {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : P x ≤ 81/800 := by
  have hq : (153/250:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  have hpq : P (153/250) ≤ 10123/100000 := by norm_num [P,Q]
  have hdq : P' (153/250) ∈ Icc (0:ℝ) (11/1000000) := by norm_num [P']
  rcases lt_trichotomy x (153/250) with hlt | heq | hgt
  · have hh := concaveOn_P.le_slope_of_hasDerivAt hx hq hlt (hasDerivAt_P (153/250))
    rw [slope_def_field] at hh
    have hh' := (le_div_iff₀ (sub_pos.mpr hlt)).mp hh
    have hg : 0 ≤ P' (153/250)*(153/250-x) := mul_nonneg hdq.1 (sub_nonneg.mpr hlt.le)
    linarith only [hpq,hh',hg]
  · rw [heq]
    linarith only [hpq]
  · have hh := concaveOn_P.slope_le_of_hasDerivAt hq hx hgt (hasDerivAt_P (153/250))
    rw [slope_def_field] at hh
    have hh' := (div_le_iff₀ (sub_pos.mpr hgt)).mp hh
    have hg : P' (153/250)*(x-153/250) ≤ 11/1000000 := by
      calc
        _ ≤ (11/1000000)*(x-153/250) := mul_le_mul_of_nonneg_right hdq.2 (sub_nonneg.mpr hgt.le)
        _ ≤ _ := by linarith only [hx.2]
    linarith only [hpq,hh',hg]

noncomputable def density (x : ℝ) : ℝ := Real.exp (-x^2/2)
noncomputable def gaussianConst : ℝ := (Real.sqrt (2*Real.pi))⁻¹
noncomputable def tail (a : ℝ) : ℝ := ∫ x in Ioi a, density x

lemma density_integrable : Integrable density := by
  change Integrable (fun x : ℝ => Real.exp (-x^2/2))
  simpa only [ show ∀ x : ℝ, -x^2/2 = -(1/2:ℝ)*x^2 by intro x; ring]
    using integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)

lemma mul_density_integrable : Integrable (fun x : ℝ => x*density x) := by
  simpa only [density, show ∀ x : ℝ, -x^2/2 = -(1/2:ℝ)*x^2 by intro x; ring]
    using integrable_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)

lemma sq_density_integrable : Integrable (fun x : ℝ => x^2*density x) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (-1:ℝ) < 2)
  simpa only [density, Real.rpow_two, show ∀ x : ℝ, -x^2/2 = -(1/2:ℝ)*x^2 by intro x; ring]
    using h

lemma hasDerivAt_density (x : ℝ) : HasDerivAt density (-x*density x) x := by
  unfold density
  refine ((((hasDerivAt_pow 2 x).neg.div_const 2).exp)).congr_deriv ?_
  dsimp only [Pi.neg_apply]
  ring_nf

lemma tendsto_density : Tendsto density atTop (𝓝 0) := by
  apply Real.tendsto_exp_atBot.comp
  convert (tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (by norm_num : (-(1/2:ℝ)) < 0) using 1
  ext x
  ring

lemma tail_first_moment (a : ℝ) : ∫ x in Ioi a, x*density x = density a := by
  have hd (x : ℝ) : HasDerivAt (fun x => -density x) (x*density x) x := by
    exact ((hasDerivAt_density x).neg).congr_deriv (by simp)
  have ht : Tendsto (fun x => -density x) atTop (𝓝 (-0)) := tendsto_density.neg
  simpa only [neg_zero, zero_sub, neg_neg] using
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hd x)
      mul_density_integrable.integrableOn ht

lemma tail_zero : gaussianConst*tail 0 = 1/2 := by
  have h : tail 0 = Real.sqrt (2*Real.pi)/2 := by
    simpa only [tail, density, show ∀ x : ℝ, -x^2/2 = -(1/2:ℝ)*x^2 by intro x; ring,
      show Real.pi/(1/2:ℝ) = 2*Real.pi by ring] using integral_gaussian_Ioi (1/2)
  rw [h, gaussianConst]
  field_simp

lemma tail_sub {a : ℝ} (ha : 0 ≤ a) : tail a = tail 0 - ∫ x in (0:ℝ)..a, density x := by
  have h := intervalIntegral.integral_Ioi_sub_Ioi density_integrable.integrableOn ha
  change tail 0-tail a = _ at h
  linarith

lemma gaussianConst_bounds : (39/100:ℝ) ≤ gaussianConst ∧ gaussianConst ≤ 398943/1000000 := by
  have hp := Real.pi_pos
  have hs := Real.sq_sqrt (show 0 ≤ 2*Real.pi by positivity)
  have hspos : 0 < Real.sqrt (2*Real.pi) := by positivity
  constructor
  · rw [gaussianConst, inv_eq_one_div, le_div_iff₀ hspos]
    have hh := Real.pi_lt_d2
    nlinarith
  · rw [gaussianConst, inv_eq_one_div, div_le_iff₀ hspos]
    have hh := Real.pi_gt_d6
    nlinarith

lemma tendsto_mul_density : Tendsto (fun x : ℝ => x*density x) atTop (𝓝 0) := by
  have ht := (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact
    (by norm_num : (0:ℝ) < 1/2) 1).mono_left atTop_le_cocompact
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  simp only [Real.rpow_one, abs_of_nonneg hx, density]
  rw [show -(1/2:ℝ)*x^2 = -x^2/2 by ring]

lemma tail_second_moment (a : ℝ) : ∫ x in Ioi a, x^2*density x = a*density a+tail a := by
  have hd (x : ℝ) : HasDerivAt (fun x => -(x*density x))
      (x^2*density x-density x) x := by
    convert ((hasDerivAt_id x).mul (hasDerivAt_density x)).neg using 1 <;> first | rfl | (dsimp; ring)
  have ht : Tendsto (fun x : ℝ => -(x*density x)) atTop (𝓝 (-0)) := tendsto_mul_density.neg
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto' (a := a) (fun x _ => hd x)
    (sq_density_integrable.sub density_integrable).integrableOn ht
  rw [integral_sub sq_density_integrable.integrableOn density_integrable.integrableOn] at hh
  change (∫ x in Ioi a, x^2*density x)-tail a = -0- -(a*density a) at hh
  linarith

noncomputable def densityUpper (x : ℝ) : ℝ := 1-x^2/2+x^4/8-x^6/48+x^8/384
noncomputable def densityLower (x : ℝ) : ℝ := 1-x^2/2+x^4/8-x^6/48
noncomputable def densityPrimitive (x : ℝ) : ℝ := x-x^3/6+x^5/40-x^7/336+x^9/3456
noncomputable def densityLowerPrimitive (x : ℝ) : ℝ := x-x^3/6+x^5/40-x^7/336

lemma integral_density_upper {a : ℝ} (ha : 0 ≤ a) :
    ∫ x in (0:ℝ)..a, density x ≤ densityPrimitive a := by
  have hd (x : ℝ) : HasDerivAt densityPrimitive (densityUpper x) x := by
    unfold densityPrimitive densityUpper
    convert (((((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
      ((hasDerivAt_pow 5 x).div_const 40)).sub ((hasDerivAt_pow 7 x).div_const 336)).add
      ((hasDerivAt_pow 9 x).div_const 3456)) using 1 <;> first | rfl | ring
  have hh : ∫ x in (0:ℝ)..a, densityUpper x = densityPrimitive a := by
    simpa only [densityPrimitive, zero_pow (by decide : 3≠0), zero_pow (by decide : 5≠0),
      zero_pow (by decide : 7≠0), zero_pow (by decide : 9≠0), zero_div, sub_zero, add_zero]
      using intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := a) (fun x _ => hd x)
        (by unfold densityUpper; apply Continuous.intervalIntegrable; fun_prop)
  rw [← hh]
  exact intervalIntegral.integral_mono_on ha density_integrable.intervalIntegrable
    (by unfold densityUpper; apply Continuous.intervalIntegrable; fun_prop)
    (fun x _ => exp_neg_sq_upper x)

lemma integral_density_lower : (479/560:ℝ) ≤ ∫ x in (0:ℝ)..1, density x := by
  have hd (x : ℝ) : HasDerivAt densityLowerPrimitive (densityLower x) x := by
    unfold densityLowerPrimitive densityLower
    convert ((((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
      ((hasDerivAt_pow 5 x).div_const 40)).sub ((hasDerivAt_pow 7 x).div_const 336)) using 1 <;>
        first | rfl | ring
  have hh : ∫ x in (0:ℝ)..1, densityLower x = 479/560 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
      (fun x _ => hd x) (by unfold densityLower; apply Continuous.intervalIntegrable; fun_prop)
    norm_num [densityLowerPrimitive] at h ⊢
    linarith
  rw [← hh]
  apply intervalIntegral.integral_mono_on (by norm_num)
    (by unfold densityLower; apply Continuous.intervalIntegrable; fun_prop)
    density_integrable.intervalIntegrable
  intro x _
  have h := exp_neg_ge_cubic (show (0:ℝ) ≤ x^2/2 by positivity)
  convert h using 1 <;> first | rfl | (unfold densityLower; ring) | (unfold density; congr 1; ring)

lemma tail_second_bound : gaussianConst*(∫ x in Ioi (1:ℝ), x^2*density x)/4 ≤ 81/800 := by
  rw [tail_second_moment, one_mul, tail_sub (by norm_num : (0:ℝ) ≤ 1)]
  have hc := gaussianConst_bounds
  have h2 := tail_zero
  have hlow := integral_density_lower
  have he : density 1 ≤ 233/384 := by
    have h := exp_neg_sq_upper 1
    norm_num at h
    simpa only [density, one_pow, neg_div] using h
  have hneg : density 1-(∫ x in (0:ℝ)..1, density x) ≤ -(31/125:ℝ) := by
    linarith
  have hh := mul_le_mul_of_nonneg_left hneg (le_trans (by norm_num : (0:ℝ) ≤ 39/100) hc.1)
  have hh' := mul_le_mul_of_nonpos_right hc.1 (by norm_num : -(31/125:ℝ) ≤ 0)
  nlinarith only [hh,hh',h2]

lemma normalized_excess_small {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) :
    a*gaussianConst*(density a-a*tail a) ≤ 81/800 := by
  have hp : 0 ≤ gaussianConst := gaussianConst_bounds.1.trans' (by norm_num)
  have hi : 0 ≤ ∫ x in (0:ℝ)..a, density x :=
    intervalIntegral.integral_nonneg ha.1 (fun x _ => (Real.exp_pos _).le)
  have hd : 0 ≤ density a := (Real.exp_pos _).le
  have hu : a*density a+a^2*(∫ x in (0:ℝ)..a, density x) ≤ Q a := by
    have h1 := mul_le_mul_of_nonneg_left (exp_neg_sq_upper a) ha.1
    have h2 := mul_le_mul_of_nonneg_left (integral_density_upper ha.1) (sq_nonneg a)
    unfold Q densityPrimitive at *
    change a*Real.exp (-a^2/2)+a^2*(∫ x in (0:ℝ)..a, density x) ≤ _
    nlinarith only [h1,h2]
  have hq : 0 ≤ Q a := (add_nonneg (mul_nonneg ha.1 hd) (mul_nonneg (sq_nonneg a) hi)).trans hu
  have h1 := mul_le_mul_of_nonneg_left hu hp
  have h2 := mul_le_mul_of_nonneg_right gaussianConst_bounds.2 hq
  have h3 := P_global_upper ha
  have h0 := tail_zero
  rw [tail_sub ha.1]
  unfold P at h3
  nlinarith only [h1,h2,h3,h0]

lemma normalized_excess_large {a : ℝ} (ha : 1 ≤ a) :
    a*gaussianConst*(density a-a*tail a) ≤ 81/800 := by
  have he : ∫ x in Ioi a, a*(x-a)*density x = a*(density a-a*tail a) := by
    have hf : (fun x : ℝ => a*(x-a)*density x) =
        (fun x => a*(x*density x-a*density x)) := by ext x; ring
    rw [hf, integral_const_mul, integral_sub mul_density_integrable.integrableOn
      (density_integrable.const_mul a).integrableOn, integral_const_mul, tail_first_moment]
    rfl
  have hu : ∫ x in Ioi a, a*(x-a)*density x ≤ (∫ x in Ioi a, x^2*density x)/4 := by
    rw [← integral_div]
    apply setIntegral_mono_on
      (by convert (mul_density_integrable.sub (density_integrable.const_mul a)).const_mul a |>.integrableOn using 1; ext x; dsimp; ring)
      (sq_density_integrable.div_const 4).integrableOn measurableSet_Ioi
    intro x _
    have h : a*(x-a) ≤ x^2/4 := by nlinarith only [sq_nonneg (x-2*a)]
    have hd : 0 ≤ density x := (Real.exp_pos _).le
    exact (mul_le_mul_of_nonneg_right h hd).trans_eq (by ring)
  have hm : (∫ x in Ioi a, x^2*density x) ≤ ∫ x in Ioi (1:ℝ), x^2*density x := by
    exact setIntegral_mono_set sq_density_integrable.integrableOn
      (ae_of_all _ (fun x => mul_nonneg (sq_nonneg x) (Real.exp_pos _).le))
      (ae_of_all _ (fun _ hx => Ioi_subset_Ioi ha hx))
  rw [he] at hu
  have hc : 0 ≤ gaussianConst := gaussianConst_bounds.1.trans' (by norm_num)
  have hu' := mul_le_mul_of_nonneg_left hu hc
  have hm' := mul_le_mul_of_nonneg_left hm hc
  have hb := tail_second_bound
  nlinarith only [hu',hm',hb]

lemma normalized_excess_bound {a : ℝ} (ha : 0 ≤ a) :
    a*gaussianConst*(density a-a*tail a) ≤ 81/800 := by
  rcases le_total a 1 with h | h
  · exact normalized_excess_small ⟨ha,h⟩
  · exact normalized_excess_large h

lemma integral_gaussianReal_std (f : ℝ → ℝ) :
    ∫ x, f x ∂gaussianReal 0 1 = gaussianConst * ∫ x, f x*density x := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal) ≠ 0), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one, smul_eq_mul, gaussianConst, density]
  ring

lemma integral_excess_gaussian (a : ℝ) : ∫ x : ℝ, max (x-a) 0 ∂gaussianReal 0 1 =
    gaussianConst*(density a-a*tail a) := by
  rw [integral_gaussianReal_std]
  congr 1
  have hh : ∫ x : ℝ, max (x-a) 0*density x = ∫ x in Ioi a, (x-a)*density x := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi a)]
    · exact setIntegral_congr_fun measurableSet_Ioi (fun x hx => by rw [max_eq_left (sub_nonneg.mpr hx.le)])
    · intro x hx
      simp only [mem_Ioi, not_lt] at hx
      rw [max_eq_right (sub_nonpos.mpr hx), zero_mul]
  rw [hh]
  simp_rw [sub_mul]
  rw [integral_sub mul_density_integrable.integrableOn (density_integrable.const_mul a).integrableOn,
    integral_const_mul, tail_first_moment]
  rfl

lemma gaussian_excess_bound {a : ℝ} (ha : 0 ≤ a) :
    a*(∫ x : ℝ, max (x-a) 0 ∂gaussianReal 0 1) ≤ 81/800 := by
  rw [integral_excess_gaussian]
  simpa only [mul_assoc] using normalized_excess_bound ha

section GeneralCell
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma map_unit_inner_gaussian (e : E) (he : ‖e‖=1) :
    (stdGaussian E).map (fun x => ⟪e,x⟫) = gaussianReal 0 1 := by
  change (stdGaussian E).map (InnerProductSpace.toDual ℝ E e) = _
  rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
    variance_dual_stdGaussian, LinearIsometryEquiv.norm_map, he]
  norm_num

lemma projection_rearrangement {A : Set E} (hA : MeasurableSet A)
    (e : E) (he : ‖e‖=1) (a : ℝ) :
    ∫ x in A, ⟪e,x⟫ ∂stdGaussian E ≤ a*(stdGaussian E).real A+
      ∫ x : ℝ, max (x-a) 0 ∂gaussianReal 0 1 := by
  let f : E → ℝ := fun x => ⟪e,x⟫
  have hi : Integrable f (stdGaussian E) := IsGaussian.integrable_id.const_inner e
  have hconst : Integrable (fun _ : E => a) (stdGaussian E) := integrable_const a
  have hpos : Integrable (fun x : E => max (f x-a) 0) (stdGaussian E) :=
    (hi.sub hconst).pos_part
  have hm : ∫ x, max (f x-a) 0 ∂stdGaussian E =
      ∫ x : ℝ, max (x-a) 0 ∂gaussianReal 0 1 := by
    rw [← integral_map (by fun_prop : AEMeasurable f (stdGaussian E))
      (by fun_prop : AEStronglyMeasurable (fun x : ℝ => max (x-a) 0) ((stdGaussian E).map f)),
      map_unit_inner_gaussian e he]
  have hp (x : E) : A.indicator f x ≤ A.indicator (fun _ => a) x+max (f x-a) 0 := by
    by_cases hx : x∈A
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      linarith only [le_max_left (f x-a) 0]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_add]
      exact le_max_right _ _
  have hh := integral_mono_ae (hi.indicator hA) ((hconst.indicator hA).add hpos)
    (ae_of_all _ hp)
  simp only [Pi.add_apply] at hh
  rw [integral_indicator hA, integral_add (hconst.indicator hA) hpos,
    integral_indicator hA, setIntegral_const, smul_eq_mul, hm, mul_comm] at hh
  exact hh

lemma cell_norm_sq_le {A : Set E} (hA : MeasurableSet A) :
    ‖∫ x in A, x ∂stdGaussian E‖^2 ≤ (81/200:ℝ)*(stdGaussian E).real A := by
  let z : E := ∫ x in A, x ∂stdGaussian E
  change ‖z‖^2 ≤ _
  by_cases hz : z=0
  · rw [hz, norm_zero, zero_pow (by decide : 2≠0)]
    positivity
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hP : 0 < (stdGaussian E).real A := by
    apply lt_of_le_of_ne measureReal_nonneg
    intro h
    have hzero : stdGaussian E A = 0 := (measureReal_eq_zero_iff (by finiteness)).mp h.symm
    apply hz
    exact setIntegral_measure_zero _ hzero
  let e : E := ‖z‖⁻¹ • z
  have he : ‖e‖=1 := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hn, inv_mul_cancel₀ hn.ne']
  have hm : ∫ x in A, ⟪e,x⟫ ∂stdGaussian E = ‖z‖ := by
    have hi : Integrable (fun x : E => x) (stdGaussian E) := IsGaussian.integrable_id
    rw [integral_inner hi.restrict]
    change ⟪‖z‖⁻¹ • z,z⟫ = ‖z‖
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  let a : ℝ := ‖z‖/(2*(stdGaussian E).real A)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hr := projection_rearrangement hA e he a
  rw [hm] at hr
  have hr' := mul_le_mul_of_nonneg_left hr ha
  have hb := gaussian_excess_bound ha
  have hh : a*‖z‖ ≤ a^2*(stdGaussian E).real A+81/800 := by
    nlinarith only [hr',hb]
  dsimp [a] at hh
  have hden : (stdGaussian E).real A ≠ 0 := hP.ne'
  field_simp at hh
  nlinarith only [hh,hP]

lemma normalized_cell_probability {A : Set E} (hA : MeasurableSet A)
    {C : ℝ} (hC : 9/(8*Real.pi) < C) :
    (884/1000:ℝ)*(‖∫ x in A, x ∂stdGaussian E‖/Real.sqrt C)^2 ≤
      (stdGaussian E).real A := by
  have hp : 0 < Real.pi := Real.pi_pos
  have hCp : 0 < C := (by positivity : (0:ℝ) < 9/(8*Real.pi)).trans hC
  have hnum : (81/200:ℝ)*(884/1000) < 9/(8*Real.pi) := by
    apply (lt_div_iff₀ (by positivity)).mpr
    nlinarith only [Real.pi_lt_d4]
  have hCc : (81/200:ℝ)*(884/1000) < C := hnum.trans hC
  have hz := cell_norm_sq_le hA
  rw [div_pow, Real.sq_sqrt hCp.le, ← mul_div_assoc]
  apply (div_le_iff₀ hCp).mpr
  have hm := mul_le_mul_of_nonneg_left hz (by norm_num : (0:ℝ) ≤ 884/1000)
  have hP : 0 ≤ (stdGaussian E).real A := measureReal_nonneg
  have hc := mul_le_mul_of_nonneg_right hCc.le hP
  nlinarith only [hm,hc]

end GeneralCell
end GaussianPropeller.OneCell

end OAI
end OneCellSec

-- ===== Mills =====
section MillsSec

namespace OAI

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open scoped RealInnerProductSpace
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
open Filter
open scoped Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
open scoped RealInnerProductSpace
open Set Filter
open scoped Topology RealInnerProductSpace
open scoped NNReal
open Set Filter
open scoped Topology RealInnerProductSpace NNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace

namespace GaussianPropeller.Mills
open OneCell

lemma tail_pos (x : ℝ) : 0 < tail x := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ (fun x => (Real.exp_pos _).le)) density_integrable.integrableOn).mpr
  simp [Function.support, Real.exp_ne_zero]

lemma hasDerivAt_tail (x : ℝ) : HasDerivAt tail (-density x) x := by
  have heq : tail = fun a => tail 0 - ∫ t in (0:ℝ)..a, density t := by
    funext a
    have hi := intervalIntegral.integral_Ioi_sub_Ioi'
      (a := 0) (b := a) density_integrable.integrableOn density_integrable.integrableOn
    change tail 0-tail a = _ at hi
    linarith only [hi]
  rw [heq]
  exact (intervalIntegral.integral_hasDerivAt_right
    (density_integrable.intervalIntegrable)
    (by exact (show StronglyMeasurable density by unfold density; fun_prop).stronglyMeasurableAtFilter) (hasDerivAt_density x).continuousAt).const_sub _

noncomputable def barrier (x : ℝ) : ℝ := (3*x+Real.sqrt (x^2+8))/4
noncomputable def barrier' (x : ℝ) : ℝ := (3+x/Real.sqrt (x^2+8))/4

lemma hasDerivAt_barrier (x : ℝ) : HasDerivAt barrier (barrier' x) x := by
  unfold barrier barrier'
  convert (((hasDerivAt_id x).const_mul 3).add
    (((hasDerivAt_pow 2 x).add_const 8).sqrt (by positivity))).div_const 4 using 1 <;>
    first | rfl | (dsimp; ring)

lemma barrier_pos {x : ℝ} (hx : 0 ≤ x) : 0 < barrier x := by
  unfold barrier
  have : 0 < Real.sqrt (x^2+8) := Real.sqrt_pos.mpr (by positivity)
  positivity

lemma barrier_ge_half {x : ℝ} (hx : 0 ≤ x) : 1/2 ≤ barrier x := by
  have hs := Real.sq_sqrt (show 0 ≤ x^2+8 by positivity)
  have hn := Real.sqrt_nonneg (x^2+8)
  unfold barrier
  nlinarith only [hs,hn,hx,sq_nonneg x]

lemma barrier_differential {x : ℝ} (hx : 0 ≤ x) :
    barrier x ^ 2 - x*barrier x - barrier' x ≤ 0 := by
  let s := Real.sqrt (x^2+8)
  have hs : s^2=x^2+8 := Real.sq_sqrt (by positivity)
  have hp : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hid : (x^2+2)^2*s^2-(x^3+6*x)^2=32 := by rw [hs]; ring
  have hh : x^3+6*x ≤ (x^2+2)*s := by
    have hnon : 0 ≤ x^3+6*x := by positivity
    have hnon' : 0 ≤ (x^2+2)*s := by positivity
    apply (sq_le_sq₀ hnon hnon').mp
    nlinarith only [hid]
  have heq : barrier x^2-x*barrier x-barrier' x =
      (x^3+6*x-(x^2+2)*s)/(8*s) := by
    dsimp [barrier,barrier']
    change ((3*x+s)/4)^2-x*((3*x+s)/4)-(3+x/s)/4 = _
    field_simp [hp.ne']
    have hsm := congrArg (fun t : ℝ => x*t) hs
    have hss := congrArg (fun t : ℝ => s*t) hs
    nlinarith only [hs,hsm,hss]
  rw [heq]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) (by positivity)

lemma tail_le_barrier {x : ℝ} (hx : 0 ≤ x) : tail x ≤ density x / barrier x := by
  let f : ℝ → ℝ := fun y => density y/barrier y-tail y
  let f' : ℝ → ℝ := fun y => density y*(barrier y^2-y*barrier y-barrier' y)/barrier y^2
  have hd (y : ℝ) (hy : 0 ≤ y) : HasDerivAt f (f' y) y := by
    refine (((hasDerivAt_density y).div (hasDerivAt_barrier y) (barrier_pos hy).ne').sub
      (hasDerivAt_tail y)).congr_deriv ?_
    dsimp only [f', Pi.div_apply, Pi.sub_apply]
    field_simp [(barrier_pos hy).ne']
    ring
  have hm : AntitoneOn f (Ici 0) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt)
    (fun y hy => div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (barrier_differential (interior_subset hy))) (sq_nonneg _))
  have ht : Tendsto (fun y => density y/barrier y) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ (by simpa using tendsto_density.const_mul 2)
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with y hy
      exact div_nonneg (Real.exp_pos _).le (barrier_pos hy).le
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with y hy
      apply (div_le_iff₀ (barrier_pos hy)).mpr
      have hh := mul_le_mul_of_nonneg_left (barrier_ge_half hy) (Real.exp_pos (-y^2/2)).le
      change density y * (1/2) ≤ density y*barrier y at hh
      nlinarith only [hh]
  have ht' : Tendsto f atTop (𝓝 0) := by
    simpa only [sub_zero, f, tail, id_eq] using ht.sub (tendsto_integral_Ioi_zero (f := density) tendsto_id)
  have hnon : 0 ≤ f x := le_of_tendsto ht' (by
    filter_upwards [eventually_ge_atTop x] with y hy
    exact hm hx (hx.trans hy) hy)
  dsimp [f] at hnon
  linarith only [hnon]

noncomputable def lambda (x : ℝ) : ℝ := density x / tail x
noncomputable def G (x : ℝ) : ℝ := lambda x * (lambda x-x)

lemma lambda_ge_barrier {x : ℝ} (hx : 0 ≤ x) : barrier x ≤ lambda x := by
  rw [lambda, le_div_iff₀ (tail_pos x)]
  have hh := (le_div_iff₀ (barrier_pos hx)).mp (tail_le_barrier hx)
  linarith only [hh]

lemma lambda_pos (x : ℝ) : 0 < lambda x := div_pos (Real.exp_pos _) (tail_pos x)

lemma hasDerivAt_lambda (x : ℝ) : HasDerivAt lambda (lambda x*(lambda x-x)) x := by
  convert (hasDerivAt_density x).div (hasDerivAt_tail x) (tail_pos x).ne' using 1 <;>
    first | rfl | (unfold lambda; field_simp [(tail_pos x).ne']; ring)

lemma hasDerivAt_G (x : ℝ) : HasDerivAt G
    (lambda x*((lambda x-x)*(2*lambda x-x)-1)) x := by
  convert (hasDerivAt_lambda x).mul ((hasDerivAt_lambda x).sub (hasDerivAt_id x)) using 1 <;>
    first | rfl | (dsimp; ring)

lemma G_monotone : MonotoneOn G (Ici 0) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun x _ => (hasDerivAt_G x).continuousAt.continuousWithinAt)
    (fun x _ => (hasDerivAt_G x).hasDerivWithinAt)
  intro x hx
  have hx' : 0 ≤ x := interior_subset hx
  apply mul_nonneg (lambda_pos x).le
  have hl := lambda_ge_barrier hx'
  have hs := Real.sq_sqrt (show 0 ≤ x^2+8 by positivity)
  have hp := Real.sqrt_nonneg (x^2+8)
  have hb : x ≤ Real.sqrt (x^2+8) := by nlinarith only [hs,hp,hx']
  have hprod := mul_nonneg (sub_nonneg.mpr hl)
    (show 0 ≤ 2*lambda x+2*barrier x-3*x by unfold barrier at *; linarith only [hl,hb,hx'])
  unfold barrier at hprod
  nlinarith only [hprod,hs]

lemma G_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ G x := by
  apply mul_nonneg (lambda_pos x).le
  have hb := lambda_ge_barrier hx
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ x^2+8 by positivity)
  have hp := Real.sqrt_nonneg (x^2+8)
  have hh : x ≤ Real.sqrt (x^2+8) := by nlinarith only [hs,hp,hx]
  dsimp [barrier] at hb
  linarith only [hb,hh]

lemma G_le_one (x : ℝ) : G x ≤ 1 := by
  have hi : Integrable (fun t : ℝ => (t-lambda x)^2*density t) volume := by
    have hh := (sq_density_integrable.sub (mul_density_integrable.const_mul (2*lambda x))).add
      (density_integrable.const_mul (lambda x^2))
    convert! hh using 1
    ext t
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hz : 0 ≤ ∫ t in Ioi x, (t-lambda x)^2*density t := by
    apply integral_nonneg
    intro t
    exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have heq : (fun t : ℝ => (t-lambda x)^2*density t) =
      fun t => (t^2*density t-2*lambda x*(t*density t))+lambda x^2*density t := by
    funext t
    ring
  rw [heq] at hz
  have h₁ : IntegrableOn (fun t : ℝ => t^2*density t-2*lambda x*(t*density t)) (Ioi x) :=
    (sq_density_integrable.sub (mul_density_integrable.const_mul (2*lambda x))).integrableOn
  have h₂ : IntegrableOn (fun t : ℝ => lambda x^2*density t) (Ioi x) :=
    (density_integrable.const_mul (lambda x^2)).integrableOn
  rw [integral_add h₁ h₂, integral_sub sq_density_integrable.integrableOn
    (show IntegrableOn (fun t : ℝ => 2*lambda x*(t*density t)) (Ioi x) volume from
      (mul_density_integrable.const_mul (2*lambda x)).integrableOn),
    integral_const_mul, integral_const_mul, tail_first_moment, tail_second_moment] at hz
  change 0 ≤ x*density x+tail x-2*lambda x*density x+lambda x^2*tail x at hz
  have he : lambda x*tail x=density x := by
    rw [lambda, div_mul_cancel₀ _ (tail_pos x).ne']
  have ht : tail x*(1-G x) ≥ 0 := by
    dsimp [G]
    nlinarith only [hz,he, congrArg (fun t : ℝ => lambda x*t) he,
      congrArg (fun t : ℝ => x*t) he]
  have h := (mul_nonneg_iff_of_pos_left (tail_pos x)).mp ht
  linarith only [h]

end GaussianPropeller.Mills

end OAI
end MillsSec

-- ===== Taylor =====
section TaylorSec

namespace OAI

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open scoped RealInnerProductSpace
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
open Filter
open scoped Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
open scoped RealInnerProductSpace
open Set Filter
open scoped Topology RealInnerProductSpace
open scoped NNReal
open Set Filter
open scoped Topology RealInnerProductSpace NNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace

open MeasureTheory Set Filter
open scoped Topology BigOperators

namespace GaussianPropeller.Taylor
noncomputable def E (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n+1), (-1:ℝ)^k*x^k/(Nat.factorial k)
noncomputable def J (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n+1), (-1:ℝ)^k*x^(2*k+1)/((2:ℝ)^k*(Nat.factorial k)*(2*k+1))

lemma E_zero (n : ℕ) : E n 0 = 1 := by
  unfold E
  rw [Finset.sum_eq_single 0]
  · norm_num
  · intro k hk hk0
    simp [zero_pow hk0]
  · simp

lemma exp_remainder {x : ℝ} (hx : 0 < x) (n : ℕ) :
    ∃ c : ℝ, Real.exp (-x)-E n x =
      (-1:ℝ)^(n+1)*Real.exp (-c)*x^(n+1)/(Nat.factorial (n+1)) := by
  obtain ⟨c,hc,h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := fun t : ℝ => Real.exp ((-1)*t)) (x₀ := 0) (x := x) (n := n) hx.ne
    (by fun_prop)
  refine ⟨c, ?_⟩
  have he : taylorWithinEval (fun t : ℝ => Real.exp ((-1)*t)) n (uIcc 0 x) 0 x = E n x := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro k hk
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx.ne)
      (by fun_prop) (by simp), iteratedDeriv_exp_const_mul]
    simp only [mul_zero, Real.exp_zero, mul_one, sub_zero, smul_eq_mul]
    ring
  rw [he, iteratedDeriv_exp_const_mul] at h
  simpa only [neg_one_mul, sub_zero, mul_assoc] using h

lemma exp_le_E_even (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ E (2*n) x := by
  obtain rfl | hp := hx.eq_or_lt
  · simp [E_zero]
  obtain ⟨c,h⟩ := exp_remainder hp (2*n)
  have hn : (-1:ℝ)^(2*n+1) = -1 := by rw [pow_add, pow_mul]; norm_num
  rw [hn] at h
  have : (-1:ℝ)*Real.exp (-c)*x^(2*n+1)/(Nat.factorial (2*n+1)) ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith [Real.exp_pos (-c)]) (pow_nonneg hx _)
    · positivity
  linarith only [h,this]

lemma E_odd_le_exp (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : E (2*n+1) x ≤ Real.exp (-x) := by
  obtain rfl | hp := hx.eq_or_lt
  · simp [E_zero]
  obtain ⟨c,h⟩ := exp_remainder hp (2*n+1)
  have hn : (-1:ℝ)^(2*n+1+1) = 1 := by rw [show 2*n+1+1=2*(n+1) by omega, pow_mul]; norm_num
  rw [hn] at h
  have : 0 ≤ (1:ℝ)*Real.exp (-c)*x^(2*n+1+1)/(Nat.factorial (2*n+1+1)) := by positivity
  linarith only [h,this]

lemma hasDerivAt_J (n : ℕ) (x : ℝ) : HasDerivAt (J n) (E n (x^2/2)) x := by
  unfold J E
  convert! HasDerivAt.sum (u := Finset.range (n+1)) (fun k hk =>
    (((hasDerivAt_pow (2*k+1) x).const_mul ((-1:ℝ)^k)).div_const
      ((2:ℝ)^k*(Nat.factorial k)*(2*k+1)))) using 1
  · funext y
    simp only [Finset.sum_apply]
  · apply Finset.sum_congr rfl
    intro k hk
    have hfact : (Nat.factorial k : ℝ) ≠ 0 := by positivity
    have hk' : (2*(k:ℝ)+1) ≠ 0 := by positivity
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [div_pow, pow_mul]
    field_simp

lemma J_zero (n : ℕ) : J n 0 = 0 := by simp [J]

lemma integral_E (n : ℕ) (x : ℝ) :
    ∫ t in (0:ℝ)..x, E n (t^2/2) = J n x := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_J n t)
    (show IntervalIntegrable (fun t : ℝ => E n (t^2/2)) volume 0 x from
      (by unfold E; exact (by fun_prop : Continuous _).intervalIntegrable _ _))
  simpa only [J_zero, sub_zero] using h

lemma integral_exp_bounds (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    J (2*n+1) x ≤ (∫ t in (0:ℝ)..x, Real.exp (-t^2/2)) ∧
      (∫ t in (0:ℝ)..x, Real.exp (-t^2/2)) ≤ J (2*n) x := by
  have hi (k : ℕ) : IntervalIntegrable (fun t : ℝ => E k (t^2/2)) volume 0 x := by
    unfold E; exact (by fun_prop : Continuous _).intervalIntegrable _ _
  have he : IntervalIntegrable (fun t : ℝ => Real.exp (-t^2/2)) volume 0 x := (by fun_prop : Continuous _).intervalIntegrable _ _
  constructor
  · rw [← integral_E]
    apply intervalIntegral.integral_mono_on hx (hi _) he
    intro t ht
    simpa only [neg_div] using E_odd_le_exp n (show (0:ℝ) ≤ t^2/2 by positivity)
  · rw [← integral_E]
    apply intervalIntegral.integral_mono_on hx he (hi _)
    intro t ht
    simpa only [neg_div] using exp_le_E_even n (show (0:ℝ) ≤ t^2/2 by positivity)
end GaussianPropeller.Taylor

end OAI
end TaylorSec

-- ===== ProbabilityBounds =====
section ProbabilityBoundsSec

namespace OAI

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open scoped RealInnerProductSpace
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
open Filter
open scoped Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
open scoped RealInnerProductSpace
open Set Filter
open scoped Topology RealInnerProductSpace
open scoped NNReal
open Set Filter
open scoped Topology RealInnerProductSpace NNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace
open MeasureTheory Set Filter
open scoped Topology BigOperators

namespace GaussianPropeller.ProbabilityBounds
open OneCell Mills Taylor
noncomputable def p (x : ℝ) : ℝ := gaussianConst*tail x

lemma gaussianConst_tight : (398942/1000000:ℝ) ≤ gaussianConst ∧ gaussianConst ≤ 398943/1000000 := by
  refine ⟨?_, gaussianConst_bounds.2⟩
  have hs := Real.sq_sqrt (show 0 ≤ 2*Real.pi by positivity)
  have hspos : 0 < Real.sqrt (2*Real.pi) := by positivity
  rw [gaussianConst, inv_eq_one_div, le_div_iff₀ hspos]
  have hh := Real.pi_lt_d6
  nlinarith

lemma p_pos (x : ℝ) : 0 < p x :=
  mul_pos (lt_of_lt_of_le (by norm_num) gaussianConst_tight.1) (tail_pos x)

lemma hasDerivAt_p (x : ℝ) : HasDerivAt p (-gaussianConst*density x) x := by
  convert (hasDerivAt_tail x).const_mul gaussianConst using 1 <;> first | rfl | ring

lemma p_antitone : Antitone p := by
  apply antitone_of_hasDerivAt_nonpos (fun x => hasDerivAt_p x)
  intro x
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith [gaussianConst_tight.1]) (Real.exp_pos _).le

lemma p_le_half {x : ℝ} (hx : 0 ≤ x) : p x ≤ 1/2 := by
  have hh := p_antitone hx
  simpa only [p,tail_zero] using hh

lemma p_taylor_lower {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (hJ : 0 ≤ J (2*n) x) :
    1/2-(398943/1000000:ℝ)*J (2*n) x ≤ p x := by
  have hh := (integral_exp_bounds n hx).2
  change (∫ t in (0:ℝ)..x, density t) ≤ J (2*n) x at hh
  have hmul := mul_le_mul_of_nonneg_left hh
    (lt_of_lt_of_le (by norm_num) gaussianConst_tight.1).le
  have hmul' := mul_le_mul_of_nonneg_right gaussianConst_tight.2 hJ
  unfold p
  rw [tail_sub hx, mul_sub, tail_zero]
  linarith only [hmul,hmul']

lemma p_taylor_upper {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (hJ : 0 ≤ J (2*n+1) x) :
    p x ≤ 1/2-(398942/1000000:ℝ)*J (2*n+1) x := by
  have hh := (integral_exp_bounds n hx).1
  change J (2*n+1) x ≤ ∫ t in (0:ℝ)..x, density t at hh
  have hmul := mul_le_mul_of_nonneg_left hh
    (lt_of_lt_of_le (by norm_num) gaussianConst_tight.1).le
  have hmul' := mul_le_mul_of_nonneg_right gaussianConst_tight.1 hJ
  unfold p
  rw [tail_sub hx, mul_sub, tail_zero]
  linarith only [hmul,hmul']

lemma lambda_taylor_upper {x : ℝ} (hx : 0 ≤ x) (n : ℕ) {L : ℝ} (hL : 0 ≤ L)
    (hJ : 0 ≤ J (2*n) x)
    (hc : (398943/1000000:ℝ)*E (2*n) (x^2/2) ≤
      L*(1/2-(398943/1000000:ℝ)*J (2*n) x)) : lambda x ≤ L := by
  have he := exp_le_E_even n (show 0 ≤ x^2/2 by positivity)
  rw [← neg_div] at he
  change density x ≤ E (2*n) (x^2/2) at he
  have hd : 0 ≤ density x := (Real.exp_pos _).le
  have hmul := mul_le_mul he gaussianConst_tight.2
    (le_trans (by norm_num) gaussianConst_tight.1) (hd.trans he)
  have ht := mul_le_mul_of_nonneg_left (p_taylor_lower hx n hJ) hL
  have hpos : 0 < gaussianConst := lt_of_lt_of_le (by norm_num) gaussianConst_tight.1
  rw [lambda, div_le_iff₀ (tail_pos x)]
  apply (mul_le_mul_iff_right₀ hpos).mp
  dsimp [p] at ht
  nlinarith only [hmul,hc,ht]

lemma G_upper_of_lambda {x L U : ℝ} (hx : 0 ≤ x) (h : lambda x ≤ L)
    (hLU : L*(L-x) ≤ U) : G x ≤ U := by
  have hl : 0 ≤ lambda x-x := (mul_nonneg_iff_of_pos_left (lambda_pos x)).mp (G_nonneg hx)
  have hh := mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ L+lambda x-x by linarith [lambda_pos x])
  unfold G
  nlinarith only [hh,hLU]

lemma certificate_005 : p (2.1) < (0.415+0.15*0.05)*0.05 ∧ G (2.1) ≤ 0.91 := by
  have hj12 : 0 ≤ J 12 (2.1) := by norm_num [J, Finset.sum_range_succ, Nat.factorial]
  have hj13 : 0 ≤ J 13 (2.1) := by norm_num [J, Finset.sum_range_succ, Nat.factorial]
  constructor
  · have ht := p_taylor_upper (by norm_num : (0:ℝ) ≤ 2.1) 6 hj13
    have hc : 1/2-(398942/1000000:ℝ)*J 13 (2.1) < (0.415+0.15*0.05)*0.05 := by
      norm_num [J, Finset.sum_range_succ, Nat.factorial]
    exact lt_of_le_of_lt ht hc
  · apply G_upper_of_lambda (by norm_num : (0:ℝ) ≤ 2.1) (L := 2.463)
    · apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj12
      norm_num [E,J, Finset.sum_range_succ, Nat.factorial]
    · norm_num

lemma certificate_014 : p (1.6) < (0.415+0.15*0.14)*0.14 ∧ G (1.6) ≤ 0.87 := by
  have hj12 : 0 ≤ J 12 (1.6) := by norm_num [J, Finset.sum_range_succ, Nat.factorial]
  have hj13 : 0 ≤ J 13 (1.6) := by norm_num [J, Finset.sum_range_succ, Nat.factorial]
  constructor
  · have ht := p_taylor_upper (by norm_num : (0:ℝ) ≤ 1.6) 6 hj13
    have hc : 1/2-(398942/1000000:ℝ)*J 13 (1.6) < (0.415+0.15*0.14)*0.14 := by
      norm_num [J, Finset.sum_range_succ, Nat.factorial]
    exact lt_of_le_of_lt ht hc
  · apply G_upper_of_lambda (by norm_num : (0:ℝ) ≤ 1.6) (L := 2.025)
    · apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj12
      norm_num [E,J, Finset.sum_range_succ, Nat.factorial]
    · norm_num

lemma certificate_024 : p (1.3) < (0.415+0.15*0.24)*0.24 ∧ G (1.3) ≤ 0.836 := by
  have hj12 : 0 ≤ J 12 (1.3) := by norm_num [J, Finset.sum_range_succ, Nat.factorial]
  have hj13 : 0 ≤ J 13 (1.3) := by norm_num [J, Finset.sum_range_succ, Nat.factorial]
  constructor
  · have ht := p_taylor_upper (by norm_num : (0:ℝ) ≤ 1.3) 6 hj13
    have hc : 1/2-(398942/1000000:ℝ)*J 13 (1.3) < (0.415+0.15*0.24)*0.24 := by
      norm_num [J, Finset.sum_range_succ, Nat.factorial]
    exact lt_of_le_of_lt ht hc
  · apply G_upper_of_lambda (by norm_num : (0:ℝ) ≤ 1.3) (L := 1.771)
    · apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj12
      norm_num [E,J, Finset.sum_range_succ, Nat.factorial]
    · norm_num

lemma certificate_033 : p (1.04) < (0.415+0.15*0.33)*0.33 ∧ G (1.04) ≤ 0.809 := by
  have hj12 : 0 ≤ J 12 (1.04) := by norm_num [J, Finset.sum_range_succ, Nat.factorial]
  have hj13 : 0 ≤ J 13 (1.04) := by norm_num [J, Finset.sum_range_succ, Nat.factorial]
  constructor
  · have ht := p_taylor_upper (by norm_num : (0:ℝ) ≤ 1.04) 6 hj13
    have hc : 1/2-(398942/1000000:ℝ)*J 13 (1.04) < (0.415+0.15*0.33)*0.33 := by
      norm_num [J, Finset.sum_range_succ, Nat.factorial]
    exact lt_of_le_of_lt ht hc
  · apply G_upper_of_lambda (by norm_num : (0:ℝ) ≤ 1.04) (L := 1.558)
    · apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj12
      norm_num [E,J, Finset.sum_range_succ, Nat.factorial]
    · norm_num

lemma certificate_041 : p (0.87) < (0.415+0.15*0.41)*0.41 ∧ G (0.87) ≤ 0.788 := by
  have hj12 : 0 ≤ J 12 (0.87) := by norm_num [J, Finset.sum_range_succ, Nat.factorial]
  have hj13 : 0 ≤ J 13 (0.87) := by norm_num [J, Finset.sum_range_succ, Nat.factorial]
  constructor
  · have ht := p_taylor_upper (by norm_num : (0:ℝ) ≤ 0.87) 6 hj13
    have hc : 1/2-(398942/1000000:ℝ)*J 13 (0.87) < (0.415+0.15*0.41)*0.41 := by
      norm_num [J, Finset.sum_range_succ, Nat.factorial]
    exact lt_of_le_of_lt ht hc
  · apply G_upper_of_lambda (by norm_num : (0:ℝ) ≤ 0.87) (L := 1.423)
    · apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj12
      norm_num [E,J, Finset.sum_range_succ, Nat.factorial]
    · norm_num

lemma certificate_048 : p (0.74) < (0.415+0.15*0.48)*0.48 ∧ G (0.74) ≤ 0.771 := by
  have hj12 : 0 ≤ J 12 (0.74) := by norm_num [J, Finset.sum_range_succ, Nat.factorial]
  have hj13 : 0 ≤ J 13 (0.74) := by norm_num [J, Finset.sum_range_succ, Nat.factorial]
  constructor
  · have ht := p_taylor_upper (by norm_num : (0:ℝ) ≤ 0.74) 6 hj13
    have hc : 1/2-(398942/1000000:ℝ)*J 13 (0.74) < (0.415+0.15*0.48)*0.48 := by
      norm_num [J, Finset.sum_range_succ, Nat.factorial]
    exact lt_of_le_of_lt ht hc
  · apply G_upper_of_lambda (by norm_num : (0:ℝ) ≤ 0.74) (L := 1.322)
    · apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj12
      norm_num [E,J, Finset.sum_range_succ, Nat.factorial]
    · norm_num

lemma certificate_054 : p (0.63) < (0.415+0.15*0.54)*0.54 ∧ G (0.63) ≤ 0.756 := by
  have hj12 : 0 ≤ J 12 (0.63) := by norm_num [J, Finset.sum_range_succ, Nat.factorial]
  have hj13 : 0 ≤ J 13 (0.63) := by norm_num [J, Finset.sum_range_succ, Nat.factorial]
  constructor
  · have ht := p_taylor_upper (by norm_num : (0:ℝ) ≤ 0.63) 6 hj13
    have hc : 1/2-(398942/1000000:ℝ)*J 13 (0.63) < (0.415+0.15*0.54)*0.54 := by
      norm_num [J, Finset.sum_range_succ, Nat.factorial]
    exact lt_of_le_of_lt ht hc
  · apply G_upper_of_lambda (by norm_num : (0:ℝ) ≤ 0.63) (L := 1.238)
    · apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj12
      norm_num [E,J, Finset.sum_range_succ, Nat.factorial]
    · norm_num

lemma certificate_059 : p (0.55) < (0.415+0.15*0.59)*0.59 ∧ G (0.55) ≤ 0.743 := by
  have hj12 : 0 ≤ J 12 (0.55) := by norm_num [J, Finset.sum_range_succ, Nat.factorial]
  have hj13 : 0 ≤ J 13 (0.55) := by norm_num [J, Finset.sum_range_succ, Nat.factorial]
  constructor
  · have ht := p_taylor_upper (by norm_num : (0:ℝ) ≤ 0.55) 6 hj13
    have hc : 1/2-(398942/1000000:ℝ)*J 13 (0.55) < (0.415+0.15*0.59)*0.59 := by
      norm_num [J, Finset.sum_range_succ, Nat.factorial]
    exact lt_of_le_of_lt ht hc
  · apply G_upper_of_lambda (by norm_num : (0:ℝ) ≤ 0.55) (L := 1.178)
    · apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj12
      norm_num [E,J, Finset.sum_range_succ, Nat.factorial]
    · norm_num

lemma certificate_064 : p (0.47) < (0.415+0.15*0.64)*0.64 ∧ G (0.47) ≤ 0.73 := by
  have hj12 : 0 ≤ J 12 (0.47) := by norm_num [J, Finset.sum_range_succ, Nat.factorial]
  have hj13 : 0 ≤ J 13 (0.47) := by norm_num [J, Finset.sum_range_succ, Nat.factorial]
  constructor
  · have ht := p_taylor_upper (by norm_num : (0:ℝ) ≤ 0.47) 6 hj13
    have hc : 1/2-(398942/1000000:ℝ)*J 13 (0.47) < (0.415+0.15*0.64)*0.64 := by
      norm_num [J, Finset.sum_range_succ, Nat.factorial]
    exact lt_of_le_of_lt ht hc
  · apply G_upper_of_lambda (by norm_num : (0:ℝ) ≤ 0.47) (L := 1.120)
    · apply lambda_taylor_upper (by norm_num) 6 (by norm_num) hj12
      norm_num [E,J, Finset.sum_range_succ, Nat.factorial]
    · norm_num

lemma exists_p {P : ℝ} (hP : 0 < P) (hPh : P ≤ 1/2) : ∃ x ≥ (0:ℝ), p x=P := by
  have ht : Tendsto p atTop (𝓝 0) := by
    convert! (tendsto_integral_Ioi_zero (f := density) (μ := volume) tendsto_id).const_mul gaussianConst using 1
    simp only [mul_zero]
  have hh := isPreconnected_Ici.intermediate_value_Ioc (a := (0:ℝ)) self_mem_Ici
    (le_principal_iff.mpr (Ici_mem_atTop (0:ℝ)))
    (show ContinuousOn p (Ici 0) from fun x _ => (hasDerivAt_p x).continuousAt.continuousWithinAt) ht
  have hm : P ∈ Ioc 0 (p 0) := by exact ⟨hP, by simpa [p,tail_zero] using hPh⟩
  exact hh hm

noncomputable def loss (x : ℝ) : ℝ := p x^2*G x

lemma loss_eq (x : ℝ) : loss x=gaussianConst^2*density x*(density x-x*tail x) := by
  unfold loss p G lambda
  field_simp [(tail_pos x).ne']

lemma hasDerivAt_loss (x : ℝ) : HasDerivAt loss
    (gaussianConst^2*density x*(x^2*tail x-x*density x-tail x)) x := by
  have he : loss = fun x => gaussianConst^2*density x*(density x-x*tail x) := funext loss_eq
  rw [he]
  convert ((hasDerivAt_density x).const_mul (gaussianConst^2)).mul
    ((hasDerivAt_density x).sub ((hasDerivAt_id x).mul (hasDerivAt_tail x))) using 1 <;>
      first | rfl | (simp only [Pi.sub_apply, Pi.mul_apply, id_eq]; ring)

lemma loss_antitone : AntitoneOn loss (Ici 0) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun x _ => (hasDerivAt_loss x).continuousAt.continuousWithinAt)
    (fun x _ => (hasDerivAt_loss x).hasDerivWithinAt)
  intro x hx
  have hx' : 0 ≤ x := interior_subset hx
  have hl : x ≤ lambda x := by
    have hh := (mul_nonneg_iff_of_pos_left (lambda_pos x)).mp (G_nonneg hx')
    linarith only [hh]
  rw [lambda, le_div_iff₀ (tail_pos x)] at hl
  apply mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
  have hh := mul_le_mul_of_nonneg_left hl hx'
  have ht : 0 < tail x := tail_pos x
  have hm : 0 ≤ x*density x := mul_nonneg hx' (Real.exp_pos _).le
  nlinarith only [hh,ht,hm]

lemma G_test_bound {a r x w U : ℝ} (ha : 0 ≤ a) (har : a ≤ r)
    (hx : 0 ≤ x) (hw : 0 ≤ w) (hp : p x=(0.415+0.15*r)*r)
    (hc : p w < (0.415+0.15*a)*a ∧ G w ≤ U) : G x ≤ U := by
  have hpw : p w < p x := by
    rw [hp]
    have hm := mul_nonneg (sub_nonneg.mpr har) (show 0 ≤ r+a by linarith)
    nlinarith only [hc.1,har,hm]
  have hxw : x ≤ w := by
    by_contra! hgt
    exact (not_lt_of_ge (p_antitone hgt.le)) hpw
  exact (G_monotone hx hw hxw).trans hc.2

lemma row_margin {a b r x U S : ℝ} (ha : 0 ≤ a) (har : a ≤ r) (hrb : r ≤ b)
    (hb : b ≤ 2/3) (hU : 0 ≤ U) (hG : G x ≤ U) (hS : 0 ≤ S)
    (hSsq : 1-a^2 ≤ S^2)
    (hc : U*(0.415+0.15*b)^2 < (9/(8*3.1416:ℝ))/(1+S)) :
    (0.415+0.15*r)^2*G x < (9/(8*Real.pi))/(1+Real.sqrt (1-r^2)) := by
  have hr : 0 ≤ r := ha.trans har
  have hr2 : r^2 ≤ (1:ℝ) := by nlinarith only [hr,hrb,hb]
  have hs := Real.sq_sqrt (show 0 ≤ 1-r^2 by linarith only [hr2])
  have hsp := Real.sqrt_nonneg (1-r^2)
  have hsq : Real.sqrt (1-r^2) ≤ S := by
    have hm := mul_nonneg (sub_nonneg.mpr har) (show 0 ≤ r+a by positivity)
    nlinarith only [hs,hsp,hSsq,hS,hm]
  have hbcoef : (0.415+0.15*r)^2 ≤ (0.415+0.15*b)^2 := by
    nlinarith only [hr,hrb, sq_nonneg (b-r)]
  have hh₁ := mul_le_mul_of_nonneg_left hG (sq_nonneg (0.415+0.15*r))
  have hh₂ := mul_le_mul_of_nonneg_right hbcoef hU
  have hB : (9/(8*3.1416:ℝ)) ≤ 9/(8*Real.pi) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith [Real.pi_lt_d4])
  have hd₁ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 9/(8*3.1416))
    (show 0 < 1+Real.sqrt (1-r^2) by positivity) (show 1+Real.sqrt (1-r^2) ≤ 1+S by linarith only [hsq])
  have hd₂ := div_le_div_of_nonneg_right hB (show 0 ≤ 1+Real.sqrt (1-r^2) by positivity)
  have hc' : (0.415+0.15*b)^2*U < (9/(8*3.1416:ℝ))/(1+S) := by simpa only [mul_comm] using hc
  exact lt_of_le_of_lt (hh₁.trans hh₂) (lt_of_lt_of_le hc' (hd₁.trans hd₂))

lemma test_probability {r x : ℝ} (hr : 0 < r) (hrcap : r ≤ 2/3) (hx : 0 ≤ x)
    (hp : p x=(0.415+0.15*r)*r) :
    (0.415+0.15*r)^2*G x < (9/(8*Real.pi))/(1+Real.sqrt (1-r^2)) := by
  by_cases h0 : r ≤ 0.05
  · apply row_margin (a := 0) (b := 0.05) (U := 1) (S := 1)
    · norm_num
    · exact hr.le
    · exact h0
    · norm_num
    · norm_num
    · exact G_le_one x
    · norm_num
    · norm_num
    · norm_num
  by_cases h1 : r ≤ 0.14
  · apply row_margin (a := 0.05) (b := 0.14) (U := 0.91) (S := 0.99875)
    · norm_num
    · exact (lt_of_not_ge h0).le
    · exact h1
    · norm_num
    · norm_num
    · exact G_test_bound (by norm_num) (lt_of_not_ge h0).le hx (by norm_num) hp certificate_005
    · norm_num
    · norm_num
    · norm_num
  by_cases h2 : r ≤ 0.24
  · apply row_margin (a := 0.14) (b := 0.24) (U := 0.87) (S := 0.99016)
    · norm_num
    · exact (lt_of_not_ge h1).le
    · exact h2
    · norm_num
    · norm_num
    · exact G_test_bound (by norm_num) (lt_of_not_ge h1).le hx (by norm_num) hp certificate_014
    · norm_num
    · norm_num
    · norm_num
  by_cases h3 : r ≤ 0.33
  · apply row_margin (a := 0.24) (b := 0.33) (U := 0.836) (S := 0.97078)
    · norm_num
    · exact (lt_of_not_ge h2).le
    · exact h3
    · norm_num
    · norm_num
    · exact G_test_bound (by norm_num) (lt_of_not_ge h2).le hx (by norm_num) hp certificate_024
    · norm_num
    · norm_num
    · norm_num
  by_cases h4 : r ≤ 0.41
  · apply row_margin (a := 0.33) (b := 0.41) (U := 0.809) (S := 0.94399)
    · norm_num
    · exact (lt_of_not_ge h3).le
    · exact h4
    · norm_num
    · norm_num
    · exact G_test_bound (by norm_num) (lt_of_not_ge h3).le hx (by norm_num) hp certificate_033
    · norm_num
    · norm_num
    · norm_num
  by_cases h5 : r ≤ 0.48
  · apply row_margin (a := 0.41) (b := 0.48) (U := 0.788) (S := 0.91209)
    · norm_num
    · exact (lt_of_not_ge h4).le
    · exact h5
    · norm_num
    · norm_num
    · exact G_test_bound (by norm_num) (lt_of_not_ge h4).le hx (by norm_num) hp certificate_041
    · norm_num
    · norm_num
    · norm_num
  by_cases h6 : r ≤ 0.54
  · apply row_margin (a := 0.48) (b := 0.54) (U := 0.771) (S := 0.87727)
    · norm_num
    · exact (lt_of_not_ge h5).le
    · exact h6
    · norm_num
    · norm_num
    · exact G_test_bound (by norm_num) (lt_of_not_ge h5).le hx (by norm_num) hp certificate_048
    · norm_num
    · norm_num
    · norm_num
  by_cases h7 : r ≤ 0.59
  · apply row_margin (a := 0.54) (b := 0.59) (U := 0.756) (S := 0.84167)
    · norm_num
    · exact (lt_of_not_ge h6).le
    · exact h7
    · norm_num
    · norm_num
    · exact G_test_bound (by norm_num) (lt_of_not_ge h6).le hx (by norm_num) hp certificate_054
    · norm_num
    · norm_num
    · norm_num
  by_cases h8 : r ≤ 0.64
  · apply row_margin (a := 0.59) (b := 0.64) (U := 0.743) (S := 0.80741)
    · norm_num
    · exact (lt_of_not_ge h7).le
    · exact h8
    · norm_num
    · norm_num
    · exact G_test_bound (by norm_num) (lt_of_not_ge h7).le hx (by norm_num) hp certificate_059
    · norm_num
    · norm_num
    · norm_num
  apply row_margin (a := 0.64) (b := (2/3)) (U := 0.73) (S := 0.76838)
  · norm_num
  · exact (lt_of_not_ge h8).le
  · exact hrcap
  · norm_num
  · norm_num
  · exact G_test_bound (by norm_num) (lt_of_not_ge h8).le hx (by norm_num) hp certificate_064
  · norm_num
  · norm_num
  · norm_num

lemma linear_quadratic_of_loss {r x : ℝ} (hr : 0 < r) (hrcap : r ≤ 2/3) (hx : 0 ≤ x)
    (hc : (9/(8*Real.pi))*r^2/(1+Real.sqrt (1-r^2)) ≤ loss x) :
    0.415*r+0.15*r^2 < p x := by
  let P₀ := (0.415+0.15*r)*r
  have hP₀ : 0 < P₀ := by dsimp [P₀]; positivity
  have hP₀h : P₀ ≤ 1/2 := by dsimp [P₀]; nlinarith only [hr,hrcap]
  obtain ⟨y,hy,hPy⟩ := exists_p hP₀ hP₀h
  have ht := test_probability hr hrcap hy hPy
  have ht' := mul_lt_mul_of_pos_right ht (sq_pos_of_pos hr)
  have htest : loss y < (9/(8*Real.pi))*r^2/(1+Real.sqrt (1-r^2)) := by
    unfold loss
    rw [hPy]
    dsimp [P₀] at *
    calc
      _ = (0.415+0.15*r)^2*G y*r^2 := by ring
      _ < (9/(8*Real.pi))/(1+Real.sqrt (1-r^2))*r^2 := ht'
      _ = _ := by ring
  by_contra! hh
  have hpx : p x ≤ p y := by rw [hPy]; dsimp [P₀]; nlinarith only [hh]
  have hyx : y ≤ x := by
    by_contra! hgt
    have hd : StrictAnti p := strictAnti_of_hasDerivAt_neg (fun z => hasDerivAt_p z)
      (fun z => mul_neg_of_neg_of_pos (by linarith [gaussianConst_tight.1]) (Real.exp_pos _))
    exact (not_lt_of_ge hpx) (hd hgt)
  have hh' := loss_antitone hy hx hyx
  exact (not_lt_of_ge (hc.trans hh')) htest

end GaussianPropeller.ProbabilityBounds

end OAI
end ProbabilityBoundsSec

-- ===== Analytic =====
section AnalyticSec

namespace OAI

universe uE

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open scoped RealInnerProductSpace
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
open Filter
open scoped Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
open scoped RealInnerProductSpace
open Set Filter
open scoped Topology RealInnerProductSpace
open scoped NNReal
open Set Filter
open scoped Topology RealInnerProductSpace NNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace
open MeasureTheory Set Filter
open scoped Topology BigOperators

open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology

namespace GaussianPropeller.Analytic

theorem integral_pos_mul_exp {b : ℝ} (hb : 0 < b) :
    ∫ r : ℝ in Ioi 0, r * Real.exp (-b * r ^ 2) = (2 * b)⁻¹ := by
  have hb' : b ≠ 0 := ne_of_gt hb
  have hd (x : ℝ) : HasDerivAt (fun x => -(2 * b)⁻¹ * Real.exp (-b * x ^ 2))
      (x * Real.exp (-b * x ^ 2)) x := by
    apply (((hasDerivAt_pow 2 x).const_mul (-b)).exp.const_mul (-(2 * b)⁻¹)).congr_deriv
    field_simp [hb']
    ring
  have ht : Tendsto (fun y : ℝ => -(2 * b)⁻¹ * Real.exp (-b * y ^ 2))
      atTop (𝓝 (-(2 * b)⁻¹ * 0)) := by
    apply Tendsto.const_mul
    exact Real.tendsto_exp_atBot.comp
      ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (neg_lt_zero.mpr hb))
  convert integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hd x)
    (integrable_mul_exp_neg_mul_sq hb).integrableOn ht using 1
  simp

theorem integral_abs_mul_exp {b : ℝ} (hb : 0 < b) :
    ∫ r : ℝ, |r| * Real.exp (-b * r ^ 2) = b⁻¹ := by
  let f : ℝ → ℝ := fun r => |r| * Real.exp (-b * r ^ 2)
  have hf : Integrable f := by
    simpa only [f, abs_mul, abs_of_pos (Real.exp_pos _)] using
      (integrable_mul_exp_neg_mul_sq hb).abs
  have hpos : ∫ r in Ioi 0, f r = (2 * b)⁻¹ := by
    rw [← integral_pos_mul_exp hb]
    exact setIntegral_congr_fun measurableSet_Ioi (fun r hr => by
      simp only [f, abs_of_pos (show (0 : ℝ) < r from hr)])
  have hneg : ∫ r in Iic 0, f r = ∫ r in Ioi 0, f r := by
    calc
      ∫ r in Iic 0, f r = ∫ r in Ioi 0, f (-r) := by
        simpa [f] using (integral_comp_neg_Ioi 0 f).symm
      _ = ∫ r in Ioi 0, f r := by simp only [f, abs_neg, neg_sq]
  change (∫ r, f r) = _
  rw [← integral_add_compl measurableSet_Ioi hf, compl_Ioi, hneg, hpos]
  field_simp
  ring

theorem integral_abs_gaussianReal_std :
    ∫ x : ℝ, |x| ∂gaussianReal 0 1 = 2 / Real.sqrt (2 * Real.pi) := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0)]
  have hfun : (fun x : ℝ => gaussianPDFReal 0 1 x • |x|) =
      (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ *
        (|x| * Real.exp (-(1 / 2 : ℝ) * x ^ 2))) := by
    ext x
    simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one, smul_eq_mul]
    rw [show -(x ^ 2) / (2 : ℝ) = -(1 / 2 : ℝ) * x ^ 2 by ring]
    ring
  rw [hfun, integral_const_mul, integral_abs_mul_exp (by norm_num : (0 : ℝ) < 1/2)]
  norm_num
  ring

theorem integral_abs_dual_stdGaussian {E : Type uE} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : StrongDual ℝ E) :
    ∫ x, |L x| ∂stdGaussian E = ‖L‖ * (2 / Real.sqrt (2 * Real.pi)) := by
  have hm : (stdGaussian E).map L = (gaussianReal 0 1).map (‖L‖ * ·) := by
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, gaussianReal_map_const_mul]
    simp only [mul_zero, mul_one, Real.toNNReal_of_nonneg (sq_nonneg ‖L‖)]
  rw [← integral_map L.continuous.aemeasurable (by fun_prop :
    AEStronglyMeasurable (fun x : ℝ => |x|) ((stdGaussian E).map L)), hm,
    integral_map (by fun_prop) (by fun_prop)]
  simp_rw [abs_mul, abs_of_nonneg (norm_nonneg L)]
  rw [integral_const_mul, integral_abs_gaussianReal_std]

theorem integral_abs_inner_stdGaussian {E : Type uE} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (v : E) :
    ∫ x, |⟪v, x⟫| ∂stdGaussian E = ‖v‖ * (2 / Real.sqrt (2 * Real.pi)) := by
  simpa only [InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.norm_map] using
    integral_abs_dual_stdGaussian (InnerProductSpace.toDual ℝ E v)

end GaussianPropeller.Analytic

end OAI
end AnalyticSec

-- ===== Attainment =====
section AttainmentSec

namespace OAI

universe uE

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open scoped RealInnerProductSpace
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
open Filter
open scoped Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
open scoped RealInnerProductSpace
open Set Filter
open scoped Topology RealInnerProductSpace
open scoped NNReal
open Set Filter
open scoped Topology RealInnerProductSpace NNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace
open MeasureTheory Set Filter
open scoped Topology BigOperators
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology

namespace GaussianPropeller.Reduction

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

theorem integral_comp_neg {d : ℕ} (f : Space d → ℝ) (hf : AEStronglyMeasurable f (gaussian d)) :
    ∫ x, f (-x) ∂gaussian d = ∫ x, f x ∂gaussian d := by
  have hm : (gaussian d).map (fun x => -x) = gaussian d :=
    stdGaussian_map (LinearIsometryEquiv.neg ℝ)
  rw [← integral_map (by fun_prop) (hm.symm ▸ hf), hm]

theorem scoreMax_three {d : ℕ} (v : Fin 3 → Space d) (x : Space d) :
    scoreMax v x = max ⟪v 0, x⟫ (max ⟪v 1, x⟫ ⟪v 2, x⟫) := by
  apply le_antisymm
  · apply (scoreMax_le_iff v x _).mpr
    intro i
    fin_cases i
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  · exact max_le (le_scoreMax v 0 x) (max_le (le_scoreMax v 1 x) (le_scoreMax v 2 x))

theorem three_range_identity (a b c : ℝ) :
    max a (max b c) + max (-a) (max (-b) (-c)) =
      (|a - b| + |a - c| + |b - c|) / 2 := by
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · simp [max_eq_right hbc, max_eq_right (hab.trans hbc),
        max_eq_left (neg_le_neg hbc), max_eq_left (neg_le_neg hab),
        abs_of_nonpos (sub_nonpos.mpr hab), abs_of_nonpos (sub_nonpos.mpr hbc),
        abs_of_nonpos (sub_nonpos.mpr (hab.trans hbc))]
      ring
    · rcases le_total a c with hac | hca
      · simp [max_eq_left hcb, max_eq_right hab,
          max_eq_right (neg_le_neg hcb), max_eq_left (neg_le_neg hac),
          abs_of_nonpos (sub_nonpos.mpr hab), abs_of_nonpos (sub_nonpos.mpr hac),
          abs_of_nonneg (sub_nonneg.mpr hcb)]
        ring
      · simp [max_eq_left hcb, max_eq_right hab,
          max_eq_right (neg_le_neg hcb), max_eq_right (neg_le_neg hca),
          abs_of_nonpos (sub_nonpos.mpr hab), abs_of_nonneg (sub_nonneg.mpr hca),
          abs_of_nonneg (sub_nonneg.mpr hcb)]
        ring
  · rcases le_total a c with hac | hca
    · simp [max_eq_right (hba.trans hac), max_eq_right hac,
        max_eq_left (neg_le_neg (hba.trans hac)), max_eq_right (neg_le_neg hba),
        abs_of_nonneg (sub_nonneg.mpr hba), abs_of_nonpos (sub_nonpos.mpr hac),
        abs_of_nonpos (sub_nonpos.mpr (hba.trans hac))]
      ring
    · rcases le_total b c with hbc | hcb
      · simp [max_eq_right hbc, max_eq_left hca,
          max_eq_left (neg_le_neg hbc), max_eq_right (neg_le_neg hba),
          abs_of_nonneg (sub_nonneg.mpr hba), abs_of_nonneg (sub_nonneg.mpr hca),
          abs_of_nonpos (sub_nonpos.mpr hbc)]
        ring
      · simp [max_eq_left hcb, max_eq_left hba,
          max_eq_right (neg_le_neg hcb), max_eq_right (neg_le_neg hca),
          abs_of_nonneg (sub_nonneg.mpr hba), abs_of_nonneg (sub_nonneg.mpr hca),
          abs_of_nonneg (sub_nonneg.mpr hcb)]
        ring

theorem width_three {d : ℕ} (v : Tuple d 3) :
    width v = (‖v.ofLp 0 - v.ofLp 1‖ + ‖v.ofLp 0 - v.ofLp 2‖ +
      ‖v.ofLp 1 - v.ofLp 2‖) / (2 * Real.sqrt (2 * Real.pi)) := by
  have he (x : Space d) : scoreMax v.ofLp x + scoreMax v.ofLp (-x) =
      (|⟪v.ofLp 0 - v.ofLp 1, x⟫| + |⟪v.ofLp 0 - v.ofLp 2, x⟫| +
        |⟪v.ofLp 1 - v.ofLp 2, x⟫|) / 2 := by
    simp only [scoreMax_three, inner_neg_right, inner_sub_left]
    exact three_range_identity _ _ _
  have hi (w : Space d) : Integrable (fun x => |⟪w, x⟫|) (gaussian d) :=
    ((integrable_id_gaussian d).const_inner w).abs
  have hneg : Integrable (fun x => scoreMax v.ofLp (-x)) (gaussian d) := by
    convert integrable_scoreMax (-v) using 1
    ext x
    simp only [scoreMax_three, PiLp.neg_apply, inner_neg_left, inner_neg_right]
  have h := integral_congr_ae (μ := gaussian d) (Filter.Eventually.of_forall he)
  rw [integral_add (integrable_scoreMax v) hneg,
    integral_comp_neg _ (integrable_scoreMax v).aestronglyMeasurable,
    integral_div] at h
  rw [integral_add (f := fun x => |⟪v.ofLp 0 - v.ofLp 1, x⟫| +
      |⟪v.ofLp 0 - v.ofLp 2, x⟫|) (g := fun x => |⟪v.ofLp 1 - v.ofLp 2, x⟫|)
      ((hi _).add (hi _)) (hi _), integral_add (hi _) (hi _)] at h
  simp_rw [gaussian, Analytic.integral_abs_inner_stdGaussian] at h
  change width v + width v = _ at h
  have hs : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  field_simp [hs] at h ⊢
  nlinarith only [h]

theorem perimeter_sq_le {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b c : E) : (‖a-b‖ + ‖a-c‖ + ‖b-c‖)^2 ≤
      9 * (‖a‖^2 + ‖b‖^2 + ‖c‖^2) := by
  have hcs : (‖a-b‖ + ‖a-c‖ + ‖b-c‖)^2 ≤
      3 * (‖a-b‖^2 + ‖a-c‖^2 + ‖b-c‖^2) := by
    nlinarith [sq_nonneg (‖a-b‖ - ‖a-c‖), sq_nonneg (‖a-b‖ - ‖b-c‖),
      sq_nonneg (‖a-c‖ - ‖b-c‖)]
  have hid : ‖a-b‖^2 + ‖a-c‖^2 + ‖b-c‖^2 =
      3 * (‖a‖^2 + ‖b‖^2 + ‖c‖^2) - ‖a+b+c‖^2 := by
    simp only [norm_sub_sq_real, norm_add_sq_real, inner_add_left]
    ring
  rw [hid] at hcs
  nlinarith [sq_nonneg ‖a+b+c‖]

theorem width_three_sq_le {d : ℕ} (v : Tuple d 3) :
    (width v)^2 ≤ (9 / (8 * Real.pi)) * ‖v‖^2 := by
  have hp := perimeter_sq_le (v.ofLp 0) (v.ofLp 1) (v.ofLp 2)
  have hnorm : ‖v‖^2 = ‖v.ofLp 0‖^2 + ‖v.ofLp 1‖^2 + ‖v.ofLp 2‖^2 := by
    simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  rw [← hnorm] at hp
  rw [width_three, div_pow]
  have hs : (2 * Real.sqrt (2 * Real.pi))^2 = 8 * Real.pi := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  rw [hs]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 8 * Real.pi)).mpr
  calc
    _ ≤ 9 * ‖v‖^2 := hp
    _ = 9 / (8 * Real.pi) * ‖v‖^2 * (8 * Real.pi) := by
      field_simp

theorem three_partition_bound {d : ℕ} {A : Fin 3 → Set (Space d)} (hA : IsPartition A) :
    value A ≤ 9 / (8 * Real.pi) := by
  have hpair : value A ≤ width (moments A) := by
    simpa only [real_inner_self_eq_norm_sq, norm_moments_sq] using
      pairing_le_width hA (moments A)
  have hsq := width_three_sq_le (moments A)
  rw [norm_moments_sq] at hsq
  have hn := value_nonneg A
  have hw : 0 ≤ width (moments A) := hn.trans hpair
  have hval := (sq_le_sq₀ hn hw).mpr hpair
  have hB : (0 : ℝ) < 9 / (8 * Real.pi) := by positivity
  nlinarith

theorem centroid_congr_ae {d : ℕ} {A B : Set (Space d)}
    (h : A =ᵐ[gaussian d] B) : centroid A = centroid B := by
  exact setIntegral_congr_set h

theorem value_congr_ae {d k : ℕ} {A B : Fin k → Set (Space d)}
    (h : ∀ i, A i =ᵐ[gaussian d] B i) : value A = value B := by
  apply Finset.sum_congr rfl
  intro i _
  rw [centroid_congr_ae (h i)]

theorem partition_congr_ae {d k : ℕ} {A B : Fin k → Set (Space d)}
    (hA : IsPartition A) (hB : ∀ i, MeasurableSet (B i))
    (h : ∀ i, A i =ᵐ[gaussian d] B i) : IsPartition B := by
  refine ⟨hB, ?_⟩
  have hh := ae_all_iff.mpr h
  filter_upwards [hA.2, hh] with x hx heq
  change ∀ i, (x ∈ A i) = (x ∈ B i) at heq
  obtain ⟨i, hi, hu⟩ := hx
  exact ⟨i, Eq.mp (heq i) hi, fun j hj => hu j (Eq.mpr (heq j) hj)⟩

theorem closedCell_eq_scoreCell_ae {d k : ℕ} (v : Fin k → Space d)
    (hv : Function.Injective v) (i : Fin k) :
    closedCell v i =ᵐ[gaussian d] scoreCell v i := by
  have ht (j : Fin k) (hij : i ≠ j) : ∀ᵐ x ∂gaussian d, ⟪v i, x⟫ ≠ ⟪v j, x⟫ := by
    rw [ae_iff]
    simpa only [not_not, inner_sub_left, sub_eq_zero] using
      gaussian_hyperplane_null (v i - v j) (sub_ne_zero.mpr (hv.ne hij)) 0
  have ht' := ae_all_iff.mpr (fun j => ae_all_iff.mpr (fun hij => ht j hij))
  filter_upwards [ht'] with x hx
  apply propext
  constructor
  · intro hc
    refine ⟨hc, fun j hji => ?_⟩
    exact lt_of_le_of_ne (hc j) (Ne.symm (hx j (ne_of_gt hji)))
  · exact fun hc => hc.1

noncomputable def axis0 (d : ℕ) (hd : 2 ≤ d) : Space d :=
  EuclideanSpace.single ⟨0, by omega⟩ 1
noncomputable def axis1 (d : ℕ) (hd : 2 ≤ d) : Space d :=
  EuclideanSpace.single ⟨1, by omega⟩ 1

noncomputable def sectorScores (d : ℕ) (hd : 2 ≤ d) : Tuple d 3 :=
  WithLp.toLp 2 ![(2 * Real.sqrt 3) • axis0 d hd,
    (-Real.sqrt 3) • axis0 d hd + (3 : ℝ) • axis1 d hd,
    (-Real.sqrt 3) • axis0 d hd - (3 : ℝ) • axis1 d hd]

theorem axis_inner (d : ℕ) (hd : 2 ≤ d) :
    ⟪axis0 d hd, axis0 d hd⟫ = 1 ∧ ⟪axis1 d hd, axis1 d hd⟫ = 1 ∧
      ⟪axis0 d hd, axis1 d hd⟫ = 0 ∧ ⟪axis1 d hd, axis0 d hd⟫ = 0 := by
  simp [axis0, axis1, EuclideanSpace.inner_single_left]

theorem sectorScores_scores (d : ℕ) (hd : 2 ≤ d) (x : Space d) :
    ⟪(sectorScores d hd).ofLp 0, x⟫ = 2 * Real.sqrt 3 * coord 0 x ∧
    ⟪(sectorScores d hd).ofLp 1, x⟫ = -Real.sqrt 3 * coord 0 x + 3 * coord 1 x ∧
    ⟪(sectorScores d hd).ofLp 2, x⟫ = -Real.sqrt 3 * coord 0 x - 3 * coord 1 x := by
  simp [sectorScores, axis0, axis1, coord, show 0 < d by omega, show 1 < d by omega,
    inner_add_left, inner_sub_left, inner_smul_left, EuclideanSpace.inner_single_left]

theorem sectorScores_closed (d : ℕ) (hd : 2 ≤ d) (i : Fin 3) :
    closedCell (sectorScores d hd).ofLp i = propeller d 3 i := by
  ext x
  obtain ⟨h0, h1, h2⟩ := sectorScores_scores d hd x
  fin_cases i <;>
    simp [closedCell, propeller, Fin.forall_fin_succ, h0, h1, h2, abs_le] <;>
    constructor <;> rintro ⟨ha, hb⟩ <;> constructor <;> linarith

theorem sectorScores_norms (d : ℕ) (hd : 2 ≤ d) :
    ‖sectorScores d hd‖^2 = 36 ∧
    ‖(sectorScores d hd).ofLp 0 - (sectorScores d hd).ofLp 1‖ = 6 ∧
    ‖(sectorScores d hd).ofLp 0 - (sectorScores d hd).ofLp 2‖ = 6 ∧
    ‖(sectorScores d hd).ofLp 1 - (sectorScores d hd).ofLp 2‖ = 6 := by
  obtain ⟨h00, h11, h01, h10⟩ := axis_inner d hd
  have hs : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hn (x : Space d) : ‖x‖^2 = ⟪x, x⟫ := (real_inner_self_eq_norm_sq x).symm
  constructor
  · rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    change ‖(2 * Real.sqrt 3) • axis0 d hd‖^2 +
      ‖(-Real.sqrt 3) • axis0 d hd + (3 : ℝ) • axis1 d hd‖^2 +
      ‖(-Real.sqrt 3) • axis0 d hd - (3 : ℝ) • axis1 d hd‖^2 = 36
    simp only [hn, inner_smul_left, inner_smul_right,
      inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      h00, h01, h10, h11, starRingEnd_apply, star_trivial]
    nlinarith only [hs]
  · have hsq (i j : Fin 3) (hij : i ≠ j) :
        ‖(sectorScores d hd).ofLp i - (sectorScores d hd).ofLp j‖^2 = 36 := by
      fin_cases i <;> fin_cases j <;> try contradiction
      all_goals dsimp [sectorScores]
      all_goals simp only [hn, inner_smul_left, inner_smul_right,
        inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
        h00, h01, h10, h11, starRingEnd_apply, star_trivial]
      all_goals nlinarith only [hs]
    have he (i j : Fin 3) (hij : i ≠ j) :
        ‖(sectorScores d hd).ofLp i - (sectorScores d hd).ofLp j‖ = 6 := by
      nlinarith [hsq i j hij, norm_nonneg ((sectorScores d hd).ofLp i - (sectorScores d hd).ofLp j)]
    exact ⟨he 0 1 (by decide), he 0 2 (by decide), he 1 2 (by decide)⟩

theorem sectorScores_injective (d : ℕ) (hd : 2 ≤ d) :
    Function.Injective (sectorScores d hd).ofLp := by
  obtain ⟨_, h01, h02, h12⟩ := sectorScores_norms d hd
  intro i j hij
  have hz : ‖(sectorScores d hd).ofLp i - (sectorScores d hd).ofLp j‖ = 0 := by
    rw [hij, sub_self, norm_zero]
  fin_cases i <;> fin_cases j <;> simp_all [norm_sub_rev]

theorem propeller_three (d : ℕ) (hd : 2 ≤ d) :
    IsPartition (propeller d 3) ∧ value (propeller d 3) = 9 / (8 * Real.pi) := by
  let v := sectorScores d hd
  have he (i : Fin 3) : propeller d 3 i =ᵐ[gaussian d] scoreCell v.ofLp i := by
    rw [← sectorScores_closed d hd i]
    exact closedCell_eq_scoreCell_ae v.ofLp (sectorScores_injective d hd) i
  have hp : IsPartition (propeller d 3) :=
    partition_congr_ae (scoreCell_partition v.ofLp)
      (fun i => by rw [← sectorScores_closed d hd i]; exact measurableSet_closedCell _ i)
      (fun i => (he i).symm)
  refine ⟨hp, le_antisymm (three_partition_bound hp) ?_⟩
  rw [value_congr_ae he]
  obtain ⟨hv, h01, h02, h12⟩ := sectorScores_norms d hd
  have hw : (width v)^2 = 36 * (9 / (8 * Real.pi)) := by
    rw [width_three, h01, h02, h12, div_pow, mul_pow,
      Real.sq_sqrt (by positivity)]
    field_simp; ring
  have hcs := norm_inner_le_norm (𝕜 := ℝ) v (moments (scoreCell v.ofLp))
  rw [pairing_scoreCell, Real.norm_eq_abs] at hcs
  have hs := (sq_le_sq₀ (abs_nonneg (width v))
    (mul_nonneg (norm_nonneg v) (norm_nonneg (moments (scoreCell v.ofLp))))).mpr hcs
  rw [sq_abs, mul_pow, norm_moments_sq, hw] at hs
  change 36 * (9 / (8 * Real.pi)) ≤ ‖sectorScores d hd‖^2 * _ at hs
  rw [hv] at hs
  linarith only [hs]

theorem append_empty_partition {d k : ℕ} {A : Fin k → Set (Space d)}
    (hA : IsPartition A) : IsPartition (Fin.lastCases ∅ A) := by
  classical
  refine ⟨?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.lastCases_last] using (MeasurableSet.empty : MeasurableSet (∅ : Set (Space d)))
    · simpa only [Fin.lastCases_castSucc] using hA.1 j
  · filter_upwards [hA.2] with x hx
    obtain ⟨i, hi, hu⟩ := hx
    refine ⟨i.castSucc, ?_, ?_⟩
    · simpa only [Fin.lastCases_castSucc] using hi
    · intro j
      refine Fin.lastCases ?_ (fun l => ?_) j
      · simp only [Fin.lastCases_last, Set.mem_empty_iff_false, false_implies]
      · intro hj
        exact congrArg Fin.castSucc (hu l (by simpa only [Fin.lastCases_castSucc] using hj))

theorem append_empty_value {d k : ℕ} (A : Fin k → Set (Space d)) :
    value (Fin.lastCases ∅ A) = value A := by
  simp [value, Fin.sum_univ_castSucc]

theorem propeller_succ (d k : ℕ) (hk : 3 ≤ k) :
    propeller d (k+1) = Fin.lastCases ∅ (propeller d k) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [propeller, show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega]
  · simp [propeller]

theorem propeller_attainment (d k : ℕ) (hd : 2 ≤ d) (hk : 3 ≤ k) :
    IsPartition (propeller d k) ∧ value (propeller d k) = 9 / (8 * Real.pi) := by
  induction k, hk using Nat.le_induction with
  | base => exact propeller_three d hd
  | succ k hk ih =>
    rw [propeller_succ d k hk]
    exact ⟨append_empty_partition ih.1, (append_empty_value _).trans ih.2⟩

theorem centroid_norm_le {d : ℕ} {A : Set (Space d)} (hA : MeasurableSet A) :
    ‖centroid A‖ ≤ 1 / Real.sqrt (2 * Real.pi) := by
  let z := centroid A
  let f : Space d → ℝ := fun x => ⟪z, x⟫
  have hi : Integrable f (gaussian d) := (integrable_id_gaussian d).const_inner z
  have he : ∫ x, (A.indicator f) x ∂gaussian d = ‖z‖^2 := by
    rw [integral_indicator hA]
    change (∫ x in A, ⟪z, x⟫ ∂gaussian d) = _
    rw [integral_inner (integrable_id_restrict d A)]
    exact real_inner_self_eq_norm_sq z
  have hz : ∫ x, f x ∂gaussian d = 0 := by
    change (∫ x, ⟪z, x⟫ ∂gaussian d) = 0
    rw [integral_inner (integrable_id_gaussian d)]
    simp only [gaussian, integral_id_stdGaussian, inner_zero_right]
  have hab : ∫ x, |f x| ∂gaussian d = ‖z‖ * (2 / Real.sqrt (2 * Real.pi)) :=
    Analytic.integral_abs_inner_stdGaussian z
  have hp (x : Space d) : A.indicator f x ≤ (|f x| + f x) / 2 := by
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      linarith only [le_abs_self (f x)]
    · rw [Set.indicator_of_notMem hx]
      linarith only [neg_abs_le (f x)]
  have h := integral_mono_ae (hi.indicator hA) ((hi.abs.add hi).div_const 2)
    (Filter.Eventually.of_forall hp)
  rw [he, integral_div] at h
  change ‖z‖^2 ≤ (∫ x, |f x| + f x ∂gaussian d) / 2 at h
  rw [integral_add hi.abs hi, hab, hz, add_zero] at h
  have hn := norm_nonneg z
  have hq : 0 ≤ 1 / Real.sqrt (2 * Real.pi) := by positivity
  have hn' : ‖z‖^2 ≤ (1 / Real.sqrt (2 * Real.pi)) * ‖z‖ := by
    convert h using 1; ring
  nlinarith only [hn, hq, hn']

theorem centroid_norm_sq_le {d : ℕ} {A : Set (Space d)} (hA : MeasurableSet A) :
    ‖centroid A‖^2 ≤ 1 / (2 * Real.pi) := by
  have h := (sq_le_sq₀ (norm_nonneg (centroid A)) (by positivity :
      0 ≤ 1 / Real.sqrt (2 * Real.pi))).mpr (centroid_norm_le hA)
  simpa only [div_pow, one_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi)] using h

theorem normalized_centroid_lt_two_thirds {d : ℕ} {A : Set (Space d)}
    (hA : MeasurableSet A) {C : ℝ} (hC : 9 / (8 * Real.pi) < C) :
    ‖centroid A‖ / Real.sqrt C < 2 / 3 := by
  have hp : 0 < Real.pi := Real.pi_pos
  have hCp : 0 < C := (by positivity : (0 : ℝ) < 9 / (8 * Real.pi)).trans hC
  have ht : 0 < Real.sqrt C := Real.sqrt_pos.mpr hCp
  have hn := centroid_norm_sq_le hA
  have hC' : 9 < C * (8 * Real.pi) := (div_lt_iff₀ (by positivity)).mp hC
  have hn' : ‖centroid A‖^2 * (2 * Real.pi) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp hn
  have hsq : 9 * ‖centroid A‖^2 < 4 * C := by nlinarith only [hC', hn', hp]
  apply (div_lt_iff₀ ht).mpr
  have ht2 := Real.sq_sqrt hCp.le
  have hz := norm_nonneg (centroid A)
  nlinarith only [hsq, ht2, hz, ht]

end GaussianPropeller.Reduction

namespace GaussianPropeller

theorem main_attainment : MainAttainment := by
  intro n hn
  exact Reduction.propeller_attainment n (n+1) (by omega) (by omega)

end GaussianPropeller

end OAI
end AttainmentSec

-- ===== CellBounds =====
section CellBoundsSec

namespace OAI

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open scoped RealInnerProductSpace
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
open Filter
open scoped Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
open scoped RealInnerProductSpace
open Set Filter
open scoped Topology RealInnerProductSpace
open scoped NNReal
open Set Filter
open scoped Topology RealInnerProductSpace NNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace
open MeasureTheory Set Filter
open scoped Topology BigOperators
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology

namespace GaussianPropeller.Reduction
open Set GaussianPropeller.Quantile GaussianPropeller.OneCell GaussianPropeller.ProbabilityBounds
open scoped RealInnerProductSpace
variable {d k : ℕ} [NeZero k]

lemma winning_inner_nonneg (z : Fin k → Space d) (hz : ∑ j,z j=0)
    (i : Fin k) {x : Space d} (hx : x ∈ closedCell z i) : 0 ≤ ⟪z i,x⟫ := by
  have hh : (0:ℝ) ≤ ∑ j : Fin k, (⟪z i,x⟫-⟪z j,x⟫) :=
    Finset.sum_nonneg (fun j _ => sub_nonneg.mpr (hx j))
  have hz' : (∑ j,⟪z j,x⟫)=0 := by rw [← sum_inner,hz,inner_zero_left]
  rw [Finset.sum_sub_distrib, hz', sub_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
  exact nonneg_of_mul_nonneg_right hh (by exact_mod_cast (NeZero.pos k))

lemma active_probability_mem (_hk : 2 ≤ k) {A : Fin k → Set (Space d)}
    (hA : MinimalOptimal A) (hpos : 0 < value A) {i : Fin k}
    (hi : gaussian d (A i) ≠ 0) : 0 < (gaussian d).real (A i) ∧ (gaussian d).real (A i) ≤ 1/2 := by
  let : IsProbabilityMeasure (gaussian d) := inferInstanceAs (IsProbabilityMeasure (stdGaussian (Space d)))
  have hP : 0 < (gaussian d).real (A i) := ENNReal.toReal_pos hi (measure_ne_top _ _)
  have hzn : centroid (A i) ≠ 0 := active_centroid_ne_zero hA hpos hi
  let e : Space d := - (‖centroid (A i)‖⁻¹ • centroid (A i))
  have he : ‖e‖=1 := by simp [e, norm_smul, norm_ne_zero_iff.mpr hzn]
  have hmap := OneCell.map_unit_inner_gaussian e he
  have hs : closedCell (fun j => centroid (A j)) i ⊆ {x | ⟪e,x⟫ ≤ 0} := by
    intro x hx
    have hn := winning_inner_nonneg (fun j => centroid (A j)) (sum_centroid_eq_zero hA.1.1) i hx
    simp only [Set.mem_ofPred_eq,e,inner_neg_left,real_inner_smul_left]
    exact neg_nonpos.mpr (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) hn)
  have heq : (gaussian d) {x | ⟪e,x⟫ ≤ 0} = (gaussianReal 0 1) (Iic 0) := by
    rw [← hmap, Measure.map_apply (by fun_prop) measurableSet_Iic]
    rfl
  refine ⟨hP, ?_⟩
  have hh := measure_mono (μ:=gaussian d) hs
  rw [← measure_congr (active_eq_closedCell_ae hA hpos hi), heq] at hh
  have hh' := ENNReal.toReal_mono (measure_ne_top _ _) hh
  change (gaussian d).real (A i) ≤ (gaussianReal 0 1).real (Iic 0) at hh'
  rw [← Φ_eq_gaussianReal, Φ_zero] at hh'
  exact hh'

lemma p_eq_Φ_neg (x : ℝ) : p x=Φ (-x) := by
  rw [Φ_neg, Φ_eq_one_sub_tail]
  simp only [φ, OneCell.gaussianConst, p, OneCell.tail, OneCell.density]
  rw [integral_const_mul]
  ring

lemma loss_eq_quantile {P : ℝ} (_hP : P ∈ Ioo (0:ℝ) 1) {x : ℝ} (hx : p x=P) :
    loss x = φ (q P)*(q P*P+φ (q P)) := by
  have hq : q P = -x := by rw [← hx, p_eq_Φ_neg, q_Φ]
  rw [hq, φ_neg, loss_eq]
  rw [← hx]
  simp only [p, φ, OneCell.gaussianConst, OneCell.density]
  ring

lemma loss_rationalize {C α r L : ℝ} (_hC : 0 < C) (hα : 0 < α)
    (_hr : 0 ≤ r) (hs : 0 ≤ 1-α*r^2)
    (hl : C*(1-Real.sqrt (1-α*r^2)) ≤ α*L) :
    C*r^2/(1+Real.sqrt (1-α*r^2)) ≤ L := by
  have hq := Real.sqrt_nonneg (1-α*r^2)
  have hq2 := Real.sq_sqrt hs
  rw [div_le_iff₀ (by positivity)]
  have hm := mul_le_mul_of_nonneg_right hl (show 0 ≤ 1+Real.sqrt (1-α*r^2) by positivity)
  have heq : C*(1-Real.sqrt (1-α*r^2))*(1+Real.sqrt (1-α*r^2)) = α*(C*r^2) := by
    calc
      _ = C*(1-Real.sqrt (1-α*r^2)^2) := by ring
      _ = _ := by rw [hq2]; ring
  rw [heq] at hm
  exact (mul_le_mul_iff_right₀ hα).mp (by simpa only [mul_assoc] using hm)

lemma minimal_loss_constraint (hk : 2 ≤ k) {A : Fin k → Set (Space d)}
    (hA : MinimalOptimal A) (hC : 9/(8*Real.pi) < value A)
    (hall : ∀ j, gaussian d (A j) ≠ 0) (i : Fin k) :
    ∃ x ≥ (0:ℝ), p x=(gaussian d).real (A i) ∧
      (value A)*(‖centroid (A i)‖/Real.sqrt (value A))^2 /
      (1+Real.sqrt (1-((k:ℝ)/((k:ℝ)-1))*(‖centroid (A i)‖/Real.sqrt (value A))^2)) ≤ loss x := by
  let C := value A
  let r := ‖centroid (A i)‖/Real.sqrt C
  let α := (k:ℝ)/((k:ℝ)-1)
  have hCp : 0 < C := (by positivity : (0:ℝ)<9/(8*Real.pi)).trans hC
  have hk1 : (1:ℝ)<k := by exact_mod_cast (show 1<k by omega)
  have hα : 0<α := div_pos (by linarith) (by linarith)
  have hP := active_probability_mem hk hA hCp (hall i)
  obtain ⟨x,hx,hpx⟩ := exists_p hP.1 hP.2
  refine ⟨x,hx,hpx,?_⟩
  have hl := (optimal_loss_lower hk hA.1 i).trans (minimal_loss_upper hk hA hCp hall i)
  rw [mul_assoc, ← loss_eq_quantile ⟨hP.1,by linarith [hP.2]⟩ hpx] at hl
  have hsq : ‖centroid (A i)‖^2 = C*r^2 := by
    dsimp [r]
    rw [div_pow, Real.sq_sqrt hCp.le]
    field_simp
  have hnon : 0 ≤ C-α*‖centroid (A i)‖^2 := by
    change 0 ≤ (∑ j, ‖centroid (A j)‖^2) - ((k:ℝ)/((k:ℝ)-1))*‖centroid (A i)‖^2
    rw [← recentered_norm_sq hk (fun j => centroid (A j)) (sum_centroid_eq_zero hA.1.1) i]
    positivity
  have hs : 0 ≤ 1-α*r^2 := by
    rw [hsq] at hnon
    nlinarith only [hnon,hCp]
  have hsqrt : Real.sqrt (C-α*‖centroid (A i)‖^2) = Real.sqrt C*Real.sqrt (1-α*r^2) := by
    rw [hsq, show C-α*(C*r^2)=C*(1-α*r^2) by ring, Real.sqrt_mul hCp.le]
  change C-Real.sqrt C*Real.sqrt (C-α*‖centroid (A i)‖^2) ≤ α*loss x at hl
  rw [hsqrt] at hl
  have ht := Real.sq_sqrt hCp.le
  apply loss_rationalize hCp hα (by positivity : 0≤r) hs
  have he : C-Real.sqrt C*(Real.sqrt C*Real.sqrt (1-α*r^2)) = C*(1-Real.sqrt (1-α*r^2)) := by
    rw [←mul_assoc, ←pow_two, ht]; ring
  rwa [he] at hl

lemma minimal_universal_loss (hk : 2 ≤ k) {A : Fin k → Set (Space d)}
    (hA : MinimalOptimal A) (hC : 9/(8*Real.pi) < value A)
    (hall : ∀ j, gaussian d (A j) ≠ 0) (i : Fin k) :
    ∃ x ≥ (0:ℝ), p x=(gaussian d).real (A i) ∧
      (9/(8*Real.pi))*(‖centroid (A i)‖/Real.sqrt (value A))^2 /
      (1+Real.sqrt (1-(‖centroid (A i)‖/Real.sqrt (value A))^2)) ≤ loss x := by
  obtain ⟨x,hx,hp,hl⟩ := minimal_loss_constraint hk hA hC hall i
  refine ⟨x,hx,hp, le_trans ?_ hl⟩
  have hCp : 0<value A := (by positivity : (0:ℝ)<9/(8*Real.pi)).trans hC
  apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hC.le (sq_nonneg _)) (by positivity)
  apply add_le_add_right
  apply Real.sqrt_le_sqrt
  have hk1 : (1:ℝ)<k := by exact_mod_cast (show 1<k by omega)
  have hα : 1≤(k:ℝ)/((k:ℝ)-1) := (le_div_iff₀ (by linarith)).mpr (by linarith)
  nlinarith only [mul_nonneg (sub_nonneg.mpr hα) (sq_nonneg (‖centroid (A i)‖/Real.sqrt (value A)))]

lemma minimal_linear_quadratic (hk : 2 ≤ k) {A : Fin k → Set (Space d)}
    (hA : MinimalOptimal A) (hC : 9/(8*Real.pi) < value A)
    (hall : ∀ j, gaussian d (A j) ≠ 0) (i : Fin k) :
    0.415*(‖centroid (A i)‖/Real.sqrt (value A))+
      0.15*(‖centroid (A i)‖/Real.sqrt (value A))^2 < (gaussian d).real (A i) := by
  have hCp : 0<value A := (by positivity : (0:ℝ)<9/(8*Real.pi)).trans hC
  obtain ⟨x,hx,hp,hl⟩ := minimal_universal_loss hk hA hC hall i
  rw [← hp]
  exact linear_quadratic_of_loss (div_pos (norm_pos_iff.mpr (active_centroid_ne_zero hA hCp (hall i)))
      (Real.sqrt_pos.mpr hCp)) (normalized_centroid_lt_two_thirds (hA.1.1.1 i) hC).le hx hl

end GaussianPropeller.Reduction

end OAI
end CellBoundsSec

-- ===== GaussianCoordinates =====
section GaussianCoordinatesSec

namespace OAI

universe uE uι

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open scoped RealInnerProductSpace
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
open Filter
open scoped Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
open scoped RealInnerProductSpace
open Set Filter
open scoped Topology RealInnerProductSpace
open scoped NNReal
open Set Filter
open scoped Topology RealInnerProductSpace NNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace
open MeasureTheory Set Filter
open scoped Topology BigOperators
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology

namespace GaussianPropeller.Analytic
section FamilyLaw
variable {E : Type uE} {ι : Type uι} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι]

lemma covariance_inner_stdGaussian (u v : E) :
    cov[fun x => ⟪u,x⟫, fun x => ⟪v,x⟫; stdGaussian E] = ⟪u,v⟫ := by
  rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
    covarianceBilin_stdGaussian, innerSL_apply_apply]

lemma hasGaussianLaw_innerFamily (v : ι → E) :
    HasGaussianLaw (fun x : E => fun i => ⟪v i,x⟫) (stdGaussian E) := by
  exact (IsGaussian.hasGaussianLaw_id (μ := stdGaussian E)).map_fun
    (ContinuousLinearMap.pi (fun i => InnerProductSpace.toDual ℝ E (v i)))

lemma indep_innerFamily (v : ι → E) (hv : Pairwise (fun i j => ⟪v i,v j⟫ = 0)) :
    iIndepFun (fun i x => ⟪v i,x⟫) (stdGaussian E) := by
  exact (hasGaussianLaw_innerFamily v).iIndepFun_of_covariance_eq_zero
    (fun i j hij => (covariance_inner_stdGaussian _ _).trans (hv hij))

lemma map_inner_stdGaussian (v : E) :
    (stdGaussian E).map (fun x => ⟪v,x⟫) = gaussianReal 0 (‖v‖^2).toNNReal := by
  change (stdGaussian E).map (InnerProductSpace.toDual ℝ E v) = _
  rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
    variance_dual_stdGaussian, LinearIsometryEquiv.norm_map]

lemma map_orthonormal_stdGaussian (v : ι → E) (hv : Orthonormal ℝ v) :
    (stdGaussian E).map (fun x => fun i => ⟪v i,x⟫) =
      Measure.pi (fun _ : ι => gaussianReal 0 1) := by
  have hi := indep_innerFamily v (fun _ _ hij => hv.2 hij)
  rw [hi.map_fun_eq_pi_map (fun _ => by fun_prop)]
  congr 1
  funext i
  rw [map_inner_stdGaussian, hv.1 i]
  norm_num

end FamilyLaw

end GaussianPropeller.Analytic

namespace GaussianPropeller.Analytic

open scoped ENNReal

section TripleLaw
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma map_orthonormal_triple_stdGaussian (v : Fin 3 → E) (hv : Orthonormal ℝ v) :
    (stdGaussian E).map (fun x => (⟪v 0,x⟫, ⟪v 1,x⟫, ⟪v 2,x⟫)) =
      (gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have hi := indep_innerFamily v (fun _ _ hij => hv.2 hij)
  have hm (i : Fin 3) : (stdGaussian E).map (fun x => ⟪v i,x⟫) = gaussianReal 0 1 := by
    rw [map_inner_stdGaussian, hv.1 i]
    norm_num
  have hp := hi.indepFun_prodMk (fun _ => by fun_prop) 1 2 0 (by decide) (by decide)
  rw [hp.symm.map_prod_eq_prod_map_map (by fun_prop) (by fun_prop), hm,
    (hi.indepFun (by decide : (1:Fin 3) ≠ 2)).map_prod_eq_prod_map_map
      (by fun_prop) (by fun_prop), hm, hm]

lemma lintegral_orthonormal_triple (v : Fin 3 → E) (hv : Orthonormal ℝ v)
    (f : ℝ × ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f (⟪v 0,x⟫,⟪v 1,x⟫,⟪v 2,x⟫) ∂stdGaussian E =
      ∫⁻ s : ℝ, (∫⁻ u : ℝ, (∫⁻ w : ℝ, f (s,u,w) ∂gaussianReal 0 1)
        ∂gaussianReal 0 1) ∂gaussianReal 0 1 := by
  rw [← lintegral_map hf (by fun_prop), map_orthonormal_triple_stdGaussian v hv,
    lintegral_prod _ hf.aemeasurable]
  apply lintegral_congr
  intro s
  exact lintegral_prod _ (hf.comp (measurable_const.prodMk measurable_id)).aemeasurable

end TripleLaw
end GaussianPropeller.Analytic

end OAI
end GaussianCoordinatesSec

-- ===== PairIntegral =====
section PairIntegralSec

namespace OAI

universe uX

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open scoped RealInnerProductSpace
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
open Filter
open scoped Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
open scoped RealInnerProductSpace
open Set Filter
open scoped Topology RealInnerProductSpace
open scoped NNReal
open Set Filter
open scoped Topology RealInnerProductSpace NNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace
open MeasureTheory Set Filter
open scoped Topology BigOperators
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology

open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace GaussianPropeller.PairIntegral

lemma integrableOn_pos_sub_pow (b : ℝ) {n : ℕ} (hn : n ≠ 0) :
    IntegrableOn (fun x : ℝ => (max (b-x) 0)^n) (Ici 0) := by
  by_cases hb : 0 ≤ b
  · have hi : IntegrableOn (fun x : ℝ => (max (b-x) 0)^n) (Icc 0 b) :=
      (by fun_prop : Continuous (fun x : ℝ => (max (b-x) 0)^n)).integrableOn_Icc
    have hz : IntegrableOn (fun x : ℝ => (max (b-x) 0)^n) (Ioi b) := by
      apply integrableOn_zero.congr_fun _ measurableSet_Ioi
      intro x hx
      have hx' : b ≤ x := le_of_lt hx
      simp only [max_eq_right (sub_nonpos.mpr hx'), zero_pow hn]
    simpa [Icc_union_Ioi_eq_Ici hb] using hi.union hz
  · apply integrableOn_zero.congr_fun _ measurableSet_Ici
    intro x hx
    have hx' : 0 ≤ x := hx
    simp only [max_eq_right (by linarith : b-x ≤ 0), zero_pow hn]

lemma integral_pos_sub_pow (b : ℝ) {n : ℕ} (hn : n ≠ 0) :
    ∫ x : ℝ in Ici 0, (max (b-x) 0)^n = (max b 0)^(n+1)/(n+1) := by
  by_cases hb : 0 ≤ b
  · rw [max_eq_left hb, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      measurableSet_Ici (show Icc 0 b ⊆ Ici 0 from fun _ hx => hx.1)]
    · rw [setIntegral_congr_fun measurableSet_Icc (fun x hx =>
        congrArg (fun z : ℝ => z^n) (max_eq_left (by linarith [hx.2] : 0 ≤ b-x)))]
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hb,
        intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^n) b]
      simp [integral_pow]
    · intro x hx
      have hxb : b < x := lt_of_not_ge (fun h => hx.2 ⟨hx.1,h⟩)
      simp [max_eq_right (by linarith : b-x ≤ 0), hn]
  · rw [max_eq_right (le_of_not_ge hb)]
    simp only [zero_pow (Nat.succ_ne_zero n), zero_div]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    have hx' : 0 ≤ x := hx
    simp only [max_eq_right (by linarith : b-x ≤ 0), zero_pow hn]

lemma lintegral_pos_sub_pow (b : ℝ) {n : ℕ} (hn : n ≠ 0) :
    ∫⁻ x : ℝ in Ici 0, ENNReal.ofReal ((max (b-x) 0)^n) =
      ENNReal.ofReal ((max b 0)^(n+1)/(n+1)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_pos_sub_pow b hn)
    (ae_of_all _ (fun _ => pow_nonneg (le_max_right _ _) _)), integral_pos_sub_pow b hn]

lemma lintegral_triangle_shifted (s : ℝ) :
    ∫⁻ a : ℝ in Ici 0, ∫⁻ b : ℝ in Ici 0,
      ENNReal.ofReal (max (3*s-a-b) 0) = ENNReal.ofReal ((max (3*s) 0)^3/6) := by
  have hl (c : ℝ) : ∫⁻ b : ℝ in Ici 0, ENNReal.ofReal (max (c-b) 0) =
      ENNReal.ofReal ((max c 0)^2/2) := by
    simpa only [pow_one, Nat.cast_one, one_add_one_eq_two] using
      lintegral_pos_sub_pow c (by decide : (1:ℕ) ≠ 0)
  simp_rw [hl]
  simp_rw [div_eq_mul_inv, ENNReal.ofReal_mul (sq_nonneg _)]
  rw [lintegral_mul_const _ (by fun_prop), lintegral_pos_sub_pow _ (by decide : (2:ℕ) ≠ 0)]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  norm_num
  ring

lemma gaussianPDF_std_le (x : ℝ) :
    gaussianPDF 0 1 x ≤ ENNReal.ofReal ((Real.sqrt (2*Real.pi))⁻¹) := by
  apply ENNReal.ofReal_le_ofReal
  simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
  have he : Real.exp (-(x^2)/2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg x])
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (mul_one _)

lemma lintegral_gaussian_std_le (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f x ∂gaussianReal 0 1 ≤
      ENNReal.ofReal ((Real.sqrt (2*Real.pi))⁻¹) * ∫⁻ x, f x := by
  rw [gaussianReal_of_var_ne_zero _ (by norm_num : (1:NNReal) ≠ 0),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hf]
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal ((Real.sqrt (2*Real.pi))⁻¹) * f x :=
      lintegral_mono (fun x => by
        simpa only [mul_comm, Pi.mul_apply] using
          mul_le_mul_right (gaussianPDF_std_le x) (f x))
    _ = _ := lintegral_const_mul _ hf

lemma lintegral_affine_volume (f : ℝ → ℝ≥0∞) (hf : Measurable f) (b : ℝ)
    {a : ℝ} (ha : a ≠ 0) :
    ∫⁻ x : ℝ, f (a*x+b) = ENNReal.ofReal |a⁻¹| * ∫⁻ u, f u := by
  have hm := lintegral_map (μ := (volume : Measure ℝ))
    (f := fun u => f (u+b)) (g := fun x => a*x)
    (by fun_prop) (by fun_prop)
  rw [← hm, Real.map_volume_mul_left ha, lintegral_smul_measure,
    lintegral_add_right_eq_self]
  rfl

lemma lintegral_affine_gaussian_le (f : ℝ → ℝ≥0∞) (hf : Measurable f) (b : ℝ)
    {a : ℝ} (ha : 0 < a) :
    ∫⁻ x : ℝ, f (a*x+b) ∂gaussianReal 0 1 ≤
      ENNReal.ofReal ((Real.sqrt (2*Real.pi)*a)⁻¹) * ∫⁻ u, f u := by
  calc
    _ ≤ ENNReal.ofReal ((Real.sqrt (2*Real.pi))⁻¹) * ∫⁻ x : ℝ, f (a*x+b) :=
      lintegral_gaussian_std_le _ (by fun_prop)
    _ = _ := by
      rw [lintegral_affine_volume f hf b ha.ne', ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity)]
      simp only [abs_of_pos (inv_pos.mpr ha), mul_inv_rev, mul_comm]

noncomputable def triangle (s u v : ℝ) : ℝ≥0∞ :=
  if u ≤ s then if v ≤ s then ENNReal.ofReal (max (s+u+v) 0) else 0 else 0

lemma measurable_triangle : Measurable (fun p : ℝ × ℝ × ℝ => triangle p.1 p.2.1 p.2.2) := by
  unfold triangle
  exact Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop))
    (Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) (by fun_prop)
      measurable_const) measurable_const

lemma lintegral_triangle (s : ℝ) :
    ∫⁻ u : ℝ, ∫⁻ v : ℝ, triangle s u v = ENNReal.ofReal ((max (3*s) 0)^3/6) := by
  calc
    _ = ∫⁻ a : ℝ, ∫⁻ b : ℝ, triangle s (s-a) (s-b) := by
      simp only [lintegral_sub_left_eq_self]
      exact (lintegral_sub_left_eq_self (fun u : ℝ => ∫⁻ v : ℝ, triangle s u v) s).symm
    _ = ∫⁻ a : ℝ in Ici 0, ∫⁻ b : ℝ in Ici 0,
        ENNReal.ofReal (max (3*s-a-b) 0) := by
      have hfun (a b : ℝ) : triangle s (s-a) (s-b) =
          (Ici (0:ℝ)).indicator (fun a => (Ici (0:ℝ)).indicator
            (fun b => ENNReal.ofReal (max (3*s-a-b) 0)) b) a := by
        simp only [triangle, Set.indicator, mem_Ici]
        simp only [show s-a ≤ s ↔ 0 ≤ a by constructor <;> intro h <;> linarith,
          show s-b ≤ s ↔ 0 ≤ b by constructor <;> intro h <;> linarith,
          show s+(s-a)+(s-b) = 3*s-a-b by ring]
      simp_rw [hfun]
      have hint (a : ℝ) :
          (∫⁻ b : ℝ, (Ici (0:ℝ)).indicator (fun a => (Ici (0:ℝ)).indicator
            (fun b => ENNReal.ofReal (max (3*s-a-b) 0)) b) a) =
          (Ici (0:ℝ)).indicator (fun a => ∫⁻ b : ℝ in Ici 0,
            ENNReal.ofReal (max (3*s-a-b) 0)) a := by
        by_cases ha : 0 ≤ a
        · simp only [Set.indicator, mem_Ici, if_pos ha]
          simpa only [Set.indicator, mem_Ici] using lintegral_indicator measurableSet_Ici
            (fun b : ℝ => ENNReal.ofReal (max (3*s-a-b) 0))
        · simp only [Set.indicator, mem_Ici, if_neg ha, lintegral_zero]
      simp_rw [hint]
      exact lintegral_indicator measurableSet_Ici _
    _ = _ := lintegral_triangle_shifted s

lemma lintegral_gaussian_pair_le (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f)
    (b : ℝ) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∫⁻ x : ℝ, (∫⁻ y : ℝ, f (a*x,b*x+c*y) ∂gaussianReal 0 1) ∂gaussianReal 0 1 ≤
      ENNReal.ofReal ((2*Real.pi*a*c)⁻¹) * ∫⁻ u : ℝ, ∫⁻ v : ℝ, f (u,v) := by
  let k := ENNReal.ofReal ((Real.sqrt (2*Real.pi)*c)⁻¹)
  have hm : Measurable (fun u : ℝ => ∫⁻ v : ℝ, f (u,v)) := hf.lintegral_prod_right'
  calc
    _ ≤ ∫⁻ x : ℝ, k * (∫⁻ v : ℝ, f (a*x,v)) ∂gaussianReal 0 1 := by
      apply lintegral_mono
      intro x
      simpa only [add_comm, k] using lintegral_affine_gaussian_le
        (fun v => f (a*x,v)) (by fun_prop) (b*x) hc
    _ = k * (∫⁻ x : ℝ, (∫⁻ v : ℝ, f (a*x,v)) ∂gaussianReal 0 1) :=
      lintegral_const_mul k (hm.comp (by fun_prop))
    _ ≤ k * (ENNReal.ofReal ((Real.sqrt (2*Real.pi)*a)⁻¹) *
        ∫⁻ u : ℝ, ∫⁻ v : ℝ, f (u,v)) := by
      gcongr
      simpa only [add_zero] using lintegral_affine_gaussian_le _ hm 0 ha
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      rw [← mul_inv]
      congr 1
      calc
        _ = (Real.sqrt (2*Real.pi))^2*a*c := by ring
        _ = _ := by rw [Real.sq_sqrt (show 0 ≤ 2*Real.pi by positivity)]

lemma integral_pos_cube_gaussian :
    ∫ x : ℝ, (max x 0)^3 ∂gaussianReal 0 1 = 2/Real.sqrt (2*Real.pi) := by
  have hc : ∫ x : ℝ in Ioi 0, x^3*Real.exp (-(1/2:ℝ)*x^2) = 2 := by
    have hh := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 3) (b := 1/2)
      (by norm_num) (by norm_num) (by norm_num)
    norm_num [Real.rpow_natCast, Real.rpow_neg, Real.Gamma_nat_eq_factorial] at hh
    simpa only [neg_mul] using hh
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal) ≠ 0)]
  have hf : (fun x : ℝ => gaussianPDFReal 0 1 x • (max x 0)^3) =
      (Real.sqrt (2*Real.pi))⁻¹ • (fun x : ℝ => (max x 0)^3*Real.exp (-(1/2:ℝ)*x^2)) := by
    ext x
    simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one, Pi.smul_apply,
      smul_eq_mul]
    rw [show -(x^2)/2 = -(1/2:ℝ)*x^2 by ring]
    ring
  rw [hf]
  change (∫ x : ℝ, (Real.sqrt (2*Real.pi))⁻¹ * ((max x 0)^3*Real.exp (-(1/2:ℝ)*x^2))) = _
  rw [integral_const_mul]
  have hs : ∫ x : ℝ, (max x 0)^3*Real.exp (-(1/2:ℝ)*x^2) = 2 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0:ℝ))]
    · rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => by
        rw [max_eq_left (le_of_lt hx)])]
      exact hc
    · intro x hx
      have hx' : x ≤ 0 := le_of_not_gt hx
      simp [max_eq_right hx']
  rw [hs]
  ring

end GaussianPropeller.PairIntegral

namespace GaussianPropeller.PairIntegral

lemma integrable_pos_cube_gaussian :
    Integrable (fun x : ℝ => (max x 0)^3) (gaussianReal 0 1) := by
  have hi : Integrable (fun x : ℝ => ‖x‖^3) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 3).integrable_norm_pow (by decide : (3:ℕ) ≠ 0)
  apply hi.mono' (by fun_prop)
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (le_max_right _ _) _)]
  apply pow_le_pow_left₀ (le_max_right _ _)
  exact max_le (le_abs_self _) (abs_nonneg _)

lemma lintegral_pos_cube_gaussian :
    ∫⁻ x : ℝ, ENNReal.ofReal ((max x 0)^3) ∂gaussianReal 0 1 =
      ENNReal.ofReal (2/Real.sqrt (2*Real.pi)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_pos_cube_gaussian
    (ae_of_all _ (fun _ => pow_nonneg (le_max_right _ _) _)), integral_pos_cube_gaussian]

lemma lintegral_triangle_gaussian {a c : ℝ} (b : ℝ) (ha : 0 < a) (hc : 0 < c) :
    ∫⁻ s : ℝ, (∫⁻ x : ℝ, (∫⁻ y : ℝ, triangle s (a*x) (b*x+c*y)
      ∂gaussianReal 0 1) ∂gaussianReal 0 1) ∂gaussianReal 0 1 ≤
      ENNReal.ofReal (9/(2*Real.pi*Real.sqrt (2*Real.pi)*a*c)) := by
  have hm : Measurable (fun s : ℝ => ENNReal.ofReal ((max (3*s) 0)^3/6)) := by fun_prop
  calc
    _ ≤ ∫⁻ s : ℝ, ENNReal.ofReal ((2*Real.pi*a*c)⁻¹) *
        ENNReal.ofReal ((max (3*s) 0)^3/6) ∂gaussianReal 0 1 := by
      apply lintegral_mono
      intro s
      exact (lintegral_gaussian_pair_le (fun p => triangle s p.1 p.2)
        (measurable_triangle.comp (measurable_const.prodMk measurable_id)) b ha hc).trans_eq
          (congrArg (ENNReal.ofReal ((2*Real.pi*a*c)⁻¹) * ·) (lintegral_triangle s))
    _ = _ := by
      have he (s : ℝ) : (max (3*s) 0)^3/6 = (9/2:ℝ)*(max s 0)^3 := by
        rw [show max (3*s) 0 = 3*max s 0 by
          by_cases hs : 0 ≤ s
          · rw [max_eq_left hs, max_eq_left (mul_nonneg (by norm_num) hs)]
          · rw [max_eq_right (le_of_not_ge hs), max_eq_right (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (le_of_not_ge hs)), mul_zero]]
        ring
      rw [lintegral_const_mul _ hm]
      simp_rw [he, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 9/2)]
      rw [lintegral_const_mul _ (by fun_prop), lintegral_pos_cube_gaussian,
        ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 9/2),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp

end GaussianPropeller.PairIntegral

namespace GaussianPropeller.PairIntegral

lemma integral_le_of_lintegral_ofReal_le {X : Type uX} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} (hf : Integrable f μ) {b : ℝ} (hb : 0 ≤ b)
    (h : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal b) : ∫ x, f x ∂μ ≤ b := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf]
  have hh := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) h
  rw [ENNReal.toReal_ofReal hb] at hh
  linarith only [hh, ENNReal.toReal_nonneg (a := ∫⁻ x, ENNReal.ofReal (-f x) ∂μ)]

end GaussianPropeller.PairIntegral

end OAI
end PairIntegralSec

-- ===== PairBounds =====
section PairBoundsSec

namespace OAI

universe uE

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open scoped RealInnerProductSpace
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
open Filter
open scoped Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
open scoped RealInnerProductSpace
open Set Filter
open scoped Topology RealInnerProductSpace
open scoped NNReal
open Set Filter
open scoped Topology RealInnerProductSpace NNReal
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace
open MeasureTheory Set Filter
open scoped Topology BigOperators
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal

namespace GaussianPropeller.PairGeometry

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma orthonormal_triple_of_gram_pos (e u v : E) (he : ‖e‖ = 1)
    (heu : ⟪e,u⟫ = 0) (hev : ⟪e,v⟫ = 0)
    (hd : 0 < ‖u‖^2*‖v‖^2-⟪u,v⟫^2) :
    ∃ (f : Fin 3 → E) (a b c : ℝ), Orthonormal ℝ f ∧
      f 0 = e ∧ 0 < a ∧ 0 < c ∧ u = a • f 1 ∧ v = b • f 1 + c • f 2 ∧
      (a*c)^2 = ‖u‖^2*‖v‖^2-⟪u,v⟫^2 := by
  have hu : u ≠ 0 := by
    intro h
    simp [h] at hd
  have ha : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let p : E := ‖u‖⁻¹ • u
  have hp : ‖p‖ = 1 := by simp [p, norm_smul, ha.ne']
  have hu' : u = ‖u‖ • p := by simp [p, smul_smul, ha.ne']
  have hep : ⟪e,p⟫ = 0 := by simp [p, inner_smul_right, heu]
  let b : ℝ := ⟪p,v⟫
  let w : E := v-b • p
  have hpw : ⟪p,w⟫ = 0 := by
    simp [w, b, inner_sub_right, inner_smul_right, hp]
  have hew : ⟪e,w⟫ = 0 := by simp [w, inner_sub_right, inner_smul_right, hev, hep]
  have hd' : ‖u‖^2*‖w‖^2 = ‖u‖^2*‖v‖^2-⟪u,v⟫^2 := by
    have h : ‖w‖^2 = ‖v‖^2-b^2 := by
      rw [show w = v-b • p from rfl, norm_sub_sq_real, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs, hp, one_pow, mul_one, inner_smul_right,
        real_inner_comm p v]
      dsimp [b]
      ring
    rw [h, hu', inner_smul_left, starRingEnd_apply, star_trivial]
    change _ = ‖‖u‖ • p‖^2 * ‖v‖^2 - (‖u‖ * b)^2
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, hp, mul_one]
    ring
  have hw : w ≠ 0 := by
    intro h
    rw [h, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero] at hd'
    linarith only [hd, hd']
  have hc : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let q : E := ‖w‖⁻¹ • w
  have hq : ‖q‖ = 1 := by simp [q, norm_smul, hc.ne']
  have hw' : w = ‖w‖ • q := by simp [q, smul_smul, hc.ne']
  have hpq : ⟪p,q⟫ = 0 := by simp [q, inner_smul_right, hpw]
  have heq : ⟪e,q⟫ = 0 := by simp [q, inner_smul_right, hew]
  refine ⟨![e,p,q], ‖u‖, b, ‖w‖, ?_, rfl, ha, hc, hu', ?_, ?_⟩
  · constructor
    · intro i
      fin_cases i <;> simpa using (by assumption : ‖_‖ = 1)
    · intro i j hij
      fin_cases i <;> fin_cases j
      all_goals first
        | exact (hij rfl).elim
        | exact hep
        | exact heq
        | exact hpq
        | exact (real_inner_comm e p).trans hep
        | exact (real_inner_comm e q).trans heq
        | exact (real_inner_comm p q).trans hpq
  · change v = b • p + ‖w‖ • q
    rw [← hw']
    dsimp [w]
    module
  · rw [mul_pow]
    exact hd'

end GaussianPropeller.PairGeometry

namespace GaussianPropeller.Pair

open GaussianPropeller.Analytic GaussianPropeller.PairIntegral GaussianPropeller.PairGeometry

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma triangle_inner_bound (e u v : E) (he : ‖e‖ = 1)
    (heu : ⟪e,u⟫ = 0) (hev : ⟪e,v⟫ = 0)
    (hd : 0 < ‖u‖^2*‖v‖^2-⟪u,v⟫^2) :
    ∫⁻ x, triangle ⟪e,x⟫ ⟪u,x⟫ ⟪v,x⟫ ∂stdGaussian E ≤
      ENNReal.ofReal (9/(2*Real.pi*Real.sqrt (2*Real.pi)*
        Real.sqrt (‖u‖^2*‖v‖^2-⟪u,v⟫^2))) := by
  obtain ⟨f,a,b,c,hf,he',ha,hc,hu,hv,hd'⟩ := orthonormal_triple_of_gram_pos e u v he heu hev hd
  have hm : Measurable (fun p : ℝ × ℝ × ℝ => triangle p.1 (a*p.2.1) (b*p.2.1+c*p.2.2)) :=
    measurable_triangle.comp (show Measurable (fun p : ℝ × ℝ × ℝ =>
      (p.1, a*p.2.1, b*p.2.1+c*p.2.2)) from by fun_prop)
  have hs : Real.sqrt (‖u‖^2*‖v‖^2-⟪u,v⟫^2) = a*c := by
    rw [← hd', Real.sqrt_sq (mul_nonneg ha.le hc.le)]
  have hfun (x : E) : triangle ⟪e,x⟫ ⟪u,x⟫ ⟪v,x⟫ =
      triangle ⟪f 0,x⟫ (a*⟪f 1,x⟫) (b*⟪f 1,x⟫+c*⟪f 2,x⟫) := by
    rw [← he', hu, hv]
    simp only [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial]
  calc
    _ = ∫⁻ t : ℝ, (∫⁻ w : ℝ, (∫⁻ y : ℝ, triangle t (a*w) (b*w+c*y)
        ∂gaussianReal 0 1) ∂gaussianReal 0 1) ∂gaussianReal 0 1 := by
      simp_rw [hfun]
      exact lintegral_orthonormal_triple f hf _ hm
    _ ≤ ENNReal.ofReal (9/(2*Real.pi*Real.sqrt (2*Real.pi)*a*c)) :=
      lintegral_triangle_gaussian b ha hc
    _ = _ := by
      rw [hs]
      congr 1
      congr 1
      ring

lemma setIntegral_inner_le_triangle (K : Set E) (hK : MeasurableSet K)
    (e u v : E) (he : ‖e‖ = 1) (heu : ⟪e,u⟫ = 0) (hev : ⟪e,v⟫ = 0)
    (hd : 0 < ‖u‖^2*‖v‖^2-⟪u,v⟫^2)
    (huK : ∀ x ∈ K, ⟪u,x⟫ ≤ ⟪e,x⟫) (hvK : ∀ x ∈ K, ⟪v,x⟫ ≤ ⟪e,x⟫)
    (hu0 : ∫ x in K, ⟪u,x⟫ ∂stdGaussian E = 0)
    (hv0 : ∫ x in K, ⟪v,x⟫ ∂stdGaussian E = 0) :
    ∫ x in K, ⟪e,x⟫ ∂stdGaussian E ≤
      9/(2*Real.pi*Real.sqrt (2*Real.pi)*Real.sqrt (‖u‖^2*‖v‖^2-⟪u,v⟫^2)) := by
  let f : E → ℝ := K.indicator (fun x => ⟪e,x⟫+⟪u,x⟫+⟪v,x⟫)
  have hi (w : E) : Integrable (fun x => ⟪w,x⟫) (stdGaussian E) :=
    IsGaussian.integrable_dual _ (InnerProductSpace.toDual ℝ E w)
  have hfi : Integrable f (stdGaussian E) := ((hi e).add (hi u) |>.add (hi v)).indicator hK
  have hfint : ∫ x, f x ∂stdGaussian E = ∫ x in K, ⟪e,x⟫ ∂stdGaussian E := by
    rw [show f = K.indicator (fun x => ⟪e,x⟫+⟪u,x⟫+⟪v,x⟫) from rfl,
      integral_indicator hK, integral_add (f := fun x => ⟪e,x⟫+⟪u,x⟫)
        ((hi e).integrableOn.add (hi u).integrableOn) (hi v).integrableOn,
      integral_add (hi e).integrableOn (hi u).integrableOn, hu0, hv0]
    ring
  rw [← hfint]
  apply integral_le_of_lintegral_ofReal_le hfi (by positivity)
  apply le_trans _ (triangle_inner_bound e u v he heu hev hd)
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ K
  · simp only [f, Set.indicator_of_mem hx, triangle, if_pos (huK x hx), if_pos (hvK x hx)]
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  · simp only [f, Set.indicator_of_notMem hx, ENNReal.ofReal_zero, zero_le]

end GaussianPropeller.Pair

namespace GaussianPropeller.Pair

open GaussianPropeller.Analytic GaussianPropeller.PairIntegral

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma integral_inner_eq_inner_integral (K : Set E) (w : E) :
    ∫ x in K, ⟪w,x⟫ ∂stdGaussian E = ⟪w, ∫ x in K, x ∂stdGaussian E⟫ := by
  exact (InnerProductSpace.toDual ℝ E w).integral_comp_comm
    IsGaussian.integrable_id.integrableOn

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma sqrt_gram_smul {u v : E} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (‖a • u‖^2*‖b • v‖^2-⟪a • u,b • v⟫^2) =
      a*b*Real.sqrt (‖u‖^2*‖v‖^2-⟪u,v⟫^2) := by
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb,
    inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
  rw [show (a*‖u‖)^2*(b*‖v‖)^2-(b*(a*⟪u,v⟫))^2 =
    (a*b)^2*(‖u‖^2*‖v‖^2-⟪u,v⟫^2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg ha hb)]

lemma centroid_residual_pair (K : Set E) (hK : MeasurableSet K)
    (z r s : E) (hz : z ≠ 0) (hzK : ∫ x in K, x ∂stdGaussian E = z)
    (hzr : ⟪z,r⟫ = 0) (hzs : ⟪z,s⟫ = 0)
    {L M : ℝ} (hL : 0 < L) (hM : 0 < M)
    (hrK : ∀ x ∈ K, ⟪r,x⟫ ≤ L*⟪z,x⟫)
    (hsK : ∀ x ∈ K, ⟪s,x⟫ ≤ M*⟪z,x⟫)
    (hd : 0 < ‖r‖^2*‖s‖^2-⟪r,s⟫^2) :
    Real.sqrt (‖r‖^2*‖s‖^2-⟪r,s⟫^2) ≤
      9*‖z‖*L*M/(2*Real.pi*Real.sqrt (2*Real.pi)) := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let e := ‖z‖⁻¹ • z
  let u := (L*‖z‖)⁻¹ • r
  let v := (M*‖z‖)⁻¹ • s
  have he : ‖e‖ = 1 := by simp [e, norm_smul, hn.ne']
  have heu : ⟪e,u⟫ = 0 := by simp [e,u,inner_smul_left,inner_smul_right,hzr]
  have hev : ⟪e,v⟫ = 0 := by simp [e,v,inner_smul_left,inner_smul_right,hzs]
  have huv : 0 < ‖u‖^2*‖v‖^2-⟪u,v⟫^2 := by
    dsimp [u,v]
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (mul_pos hL hn)),
      abs_of_pos (inv_pos.mpr (mul_pos hM hn)), inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial]
    nlinarith only [mul_pos (sq_pos_of_pos (inv_pos.mpr (mul_pos hL hn)))
      (mul_pos (sq_pos_of_pos (inv_pos.mpr (mul_pos hM hn))) hd)]
  have huK (x : E) (hx : x ∈ K) : ⟪u,x⟫ ≤ ⟪e,x⟫ := by
    simp only [u,e,inner_smul_left,starRingEnd_apply,star_trivial]
    have hh := mul_le_mul_of_nonneg_left (hrK x hx) (inv_nonneg.mpr (mul_pos hL hn).le)
    calc
      _ ≤ (L*‖z‖)⁻¹*(L*⟪z,x⟫) := hh
      _ = _ := by field_simp
  have hvK (x : E) (hx : x ∈ K) : ⟪v,x⟫ ≤ ⟪e,x⟫ := by
    simp only [v,e,inner_smul_left,starRingEnd_apply,star_trivial]
    have hh := mul_le_mul_of_nonneg_left (hsK x hx) (inv_nonneg.mpr (mul_pos hM hn).le)
    calc
      _ ≤ (M*‖z‖)⁻¹*(M*⟪z,x⟫) := hh
      _ = _ := by field_simp
  have hu0 : ∫ x in K, ⟪u,x⟫ ∂stdGaussian E = 0 := by
    rw [integral_inner_eq_inner_integral, hzK]
    simp only [u, inner_smul_left, starRingEnd_apply, star_trivial,
      real_inner_comm z r, hzr, mul_zero]
  have hv0 : ∫ x in K, ⟪v,x⟫ ∂stdGaussian E = 0 := by
    rw [integral_inner_eq_inner_integral, hzK]
    simp only [v, inner_smul_left, starRingEnd_apply, star_trivial,
      real_inner_comm z s, hzs, mul_zero]
  have heK : ∫ x in K, ⟪e,x⟫ ∂stdGaussian E = ‖z‖ := by
    rw [integral_inner_eq_inner_integral, hzK]
    simp only [e,inner_smul_left,starRingEnd_apply,star_trivial,real_inner_self_eq_norm_sq]
    field_simp
  have hh := setIntegral_inner_le_triangle K hK e u v he heu hev huv huK hvK hu0 hv0
  rw [heK] at hh
  have hsqrt : Real.sqrt (‖u‖^2*‖v‖^2-⟪u,v⟫^2) =
      (L*‖z‖)⁻¹*(M*‖z‖)⁻¹*Real.sqrt (‖r‖^2*‖s‖^2-⟪r,s⟫^2) :=
    sqrt_gram_smul (by positivity) (by positivity)
  rw [hsqrt] at hh
  have hp : 0 < Real.sqrt (‖r‖^2*‖s‖^2-⟪r,s⟫^2) := Real.sqrt_pos.mpr hd
  have hc : 0 < 2*Real.pi*Real.sqrt (2*Real.pi) := by positivity
  have hh' := (le_div_iff₀ (show 0 < 2*Real.pi*Real.sqrt (2*Real.pi)*
      ((L*‖z‖)⁻¹*(M*‖z‖)⁻¹*Real.sqrt (‖r‖^2*‖s‖^2-⟪r,s⟫^2)) by positivity)).mp hh
  apply (le_div_iff₀ hc).mpr
  have := mul_le_mul_of_nonneg_right hh' (show 0 ≤ ‖z‖*L*M by positivity)
  convert this using 1 <;> field_simp

end GaussianPropeller.Pair

end OAI
end PairBoundsSec


