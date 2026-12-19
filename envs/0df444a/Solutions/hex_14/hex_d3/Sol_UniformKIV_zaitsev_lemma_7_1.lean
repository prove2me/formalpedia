-- Prove2me | solution 1 for UniformKIV.zaitsev_lemma_7_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T09:04:20.620344+00:00
-- url     : https://prove2.me/submissions/fa49471a-7f6c-422b-9a35-d28bcbc7f130
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian
import Theorems.hex_1f.hex_bf.Thm_UniformKIV_zaitsev_lemma_6_2

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory UniformKIV

namespace UniformKIV.Z71

variable {m : ℕ}

/-- First `m` coordinates. -/
noncomputable def initL (m : ℕ) : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (fun i : Fin m => x (Fin.castSucc i))
      map_add' := fun x y => by ext i; simp
      map_smul' := fun c x => by ext i; simp }

@[simp] lemma initL_apply (x : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin m) :
    initL m x i = x (Fin.castSucc i) := rfl

/-- Append a last coordinate. -/
noncomputable def join (p : EuclideanSpace ℝ (Fin m) × ℝ) : EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp p.1) p.2)

@[simp] lemma join_castSucc (p : EuclideanSpace ℝ (Fin m) × ℝ) (i : Fin m) :
    join p (Fin.castSucc i) = p.1 i := by
  simp [join]

@[simp] lemma join_last (p : EuclideanSpace ℝ (Fin m) × ℝ) : join p (Fin.last m) = p.2 := by
  simp [join]

@[simp] lemma initL_join (p : EuclideanSpace ℝ (Fin m) × ℝ) : initL m (join p) = p.1 := by
  ext i; simp

lemma join_init (x : EuclideanSpace ℝ (Fin (m + 1))) : join (initL m x, x (Fin.last m)) = x := by
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp
  · simp

lemma update_eq_join (x : EuclideanSpace ℝ (Fin (m + 1))) (s : ℝ) :
    WithLp.toLp 2 (Function.update (WithLp.ofLp x) (Fin.last m) s) = join (initL m x, s) := by
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp
  · simp [Function.update_of_ne (Fin.castSucc_lt_last i).ne]

lemma continuous_join : Continuous (join (m := m)) := by
  unfold join
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun i => ?_
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp; fun_prop
  · simp only [Fin.snoc_castSucc]
    exact (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst)

lemma inner_join (p : EuclideanSpace ℝ (Fin m) × ℝ) (h : EuclideanSpace ℝ (Fin (m + 1))) :
    ⟪join p, h⟫_ℝ = ⟪p.1, initL m h⟫_ℝ + p.2 * h (Fin.last m) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Fin.sum_univ_castSucc]
  simp [mul_comm]

lemma inner_split (x h : EuclideanSpace ℝ (Fin (m + 1))) :
    ⟪x, h⟫_ℝ = ⟪initL m x, initL m h⟫_ℝ + x (Fin.last m) * h (Fin.last m) := by
  conv_lhs => rw [← join_init x]
  rw [inner_join]

lemma norm_sq_split (x : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖x‖ ^ 2 = ‖initL m x‖ ^ 2 + x (Fin.last m) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_split, sq]

lemma norm_initL_le (x : EuclideanSpace ℝ (Fin (m + 1))) : ‖initL m x‖ ≤ ‖x‖ := by
  have := norm_sq_split x
  nlinarith [sq_nonneg (x (Fin.last m)), norm_nonneg (initL m x), norm_nonneg x]

lemma norm_join_zero (t : EuclideanSpace ℝ (Fin m)) : ‖join (t, 0)‖ = ‖t‖ := by
  have := norm_sq_split (join (t, (0 : ℝ)))
  simp at this
  exact this


section Outer
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma outer_apply' (x y v : E) : outer x y v = ⟪y, v⟫_ℝ • x := by
  simp [outer]

lemma norm_outer_le (x y : E) : ‖outer x y‖ ≤ ‖x‖ * ‖y‖ := by
  unfold outer
  rw [ContinuousLinearMap.norm_smulRight_apply]; simp [mul_comm]

lemma continuous_outer : Continuous (fun p : E × E => outer p.1 p.2) := by
  unfold outer; fun_prop

lemma quad [CompleteSpace E] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → E)
    (hf : AEStronglyMeasurable f P) (hf2 : Integrable (fun ω => ‖f ω‖ ^ 2) P) (h : E) :
    ⟪h, (∫ ω, outer (f ω) (f ω) ∂P) h⟫_ℝ = ∫ ω, ⟪h, f ω⟫_ℝ ^ 2 ∂P := by
  have hint : Integrable (fun ω => outer (f ω) (f ω)) P := by
    have hm : AEStronglyMeasurable (fun ω => outer (f ω) (f ω)) P :=
      continuous_outer.comp_aestronglyMeasurable (hf.prodMk hf)
    refine hf2.mono' hm (Filter.Eventually.of_forall fun ω => ?_)
    exact (norm_outer_le _ _).trans (by rw [sq])
  rw [ContinuousLinearMap.integral_apply hint]
  have hi : Integrable (fun ω => outer (f ω) (f ω) h) P :=
    (ContinuousLinearMap.apply ℝ E h).integrable_comp hint
  rw [← integral_inner hi]
  congr 1; funext ω
  rw [outer_apply', inner_smul_right, real_inner_comm h (f ω), sq]

end Outer

section Gauss
variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace F] [BorelSpace F]

lemma gauss_map {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → H)
    (hf : AEStronglyMeasurable f P) (hf2 : Integrable (fun ω => ‖f ω‖ ^ 2) P)
    (ν : Measure H) (hν : IsGaussianWithCov ν (∫ ω, outer (f ω) (f ω) ∂P)) (T : H →L[ℝ] F) :
    IsGaussianWithCov (ν.map T) (∫ ω, outer (T (f ω)) (T (f ω)) ∂P) := by
  haveI := hν.1
  refine ⟨Measure.isProbabilityMeasure_map T.measurable.aemeasurable, fun h => ?_⟩
  have hm : Measurable (fun z : F => ⟪z, h⟫_ℝ) := (continuous_id.inner continuous_const).measurable
  rw [Measure.map_map hm T.measurable]
  have e : (fun z : F => ⟪z, h⟫_ℝ) ∘ T = fun x => ⟪x, (ContinuousLinearMap.adjoint T) h⟫_ℝ := by
    funext x; simp [ContinuousLinearMap.adjoint_inner_right]
  have hTf : AEStronglyMeasurable (fun ω => T (f ω)) P := T.continuous.comp_aestronglyMeasurable hf
  have hTf2 : Integrable (fun ω => ‖T (f ω)‖ ^ 2) P := by
    refine (hf2.const_mul (‖T‖ ^ 2)).mono' (hTf.norm.pow 2) (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_pow, abs_norm, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2
  rw [e, hν.2, quad P f hf hf2, quad P _ hTf hTf2]
  congr 3; funext ω
  rw [real_inner_comm, ContinuousLinearMap.adjoint_inner_right, real_inner_comm]

lemma charFun_eq_map (ν : Measure F) (t : F) :
    charFun ν t = charFun (ν.map fun x => ⟪x, t⟫_ℝ) 1 := by
  have hm : Measurable (fun z : F => ⟪z, t⟫_ℝ) := (continuous_id.inner continuous_const).measurable
  rw [charFun_apply, charFun_apply_real, integral_map hm.aemeasurable (by fun_prop)]
  simp

lemma gauss_unique [SecondCountableTopology F] {μ ν : Measure F} {C : F →L[ℝ] F}
    (hμ : IsGaussianWithCov μ C) (hν : IsGaussianWithCov ν C) : μ = ν := by
  haveI := hμ.1; haveI := hν.1
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_eq_map μ, charFun_eq_map ν, hμ.2, hν.2]

end Gauss

section Maps
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
lemma bdd_int (ρ : Measure H) [IsProbabilityMeasure ρ] {a : ℝ} (ha : ∀ᵐ x ∂ρ, ‖x‖ ≤ a) :
    Integrable (fun x : H => x) ρ ∧ Integrable (fun x : H => ‖x‖ ^ 2) ρ := by
  refine ⟨(integrable_const a).mono' aestronglyMeasurable_id (ha.mono fun x hx => hx), ?_⟩
  refine (integrable_const (a ^ 2)).mono' (continuous_norm.pow 2).aestronglyMeasurable
    (ha.mono fun x hx => ?_)
  rw [Real.norm_eq_abs, abs_pow, abs_norm]
  exact pow_le_pow_left₀ (norm_nonneg _) hx 2

lemma map_bdd (ρ : Measure H) {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F]
    [BorelSpace F] (T : H → F) (hT : Continuous T) {a c : ℝ} (ha : ∀ᵐ x ∂ρ, ‖x‖ ≤ a)
    (hc : ∀ x, ‖T x‖ ≤ c * ‖x‖) (hc0 : 0 ≤ c) : ∀ᵐ y ∂(ρ.map T), ‖y‖ ≤ c * a := by
  rw [ae_map_iff hT.measurable.aemeasurable (measurableSet_le measurable_norm measurable_const)]
  exact ha.mono fun x hx => (hc x).trans (mul_le_mul_of_nonneg_left hx hc0)

lemma map_mean (ρ : Measure H) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [TopologicalSpace.SeparableSpace F] [MeasurableSpace F] [BorelSpace F] (T : H →L[ℝ] F)
    (hi : Integrable (fun x : H => x) ρ) (hmean : ∫ x, x ∂ρ = 0) : ∫ y, y ∂(ρ.map T) = 0 := by
  have e := integral_map (μ := ρ) T.measurable.aemeasurable (f := fun y : F => y)
    aestronglyMeasurable_id
  rw [e, T.integral_comp_comm hi, hmean, map_zero]

lemma map_cov (ρ : Measure H) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [TopologicalSpace.SeparableSpace F] [MeasurableSpace F] [BorelSpace F] (T : H →L[ℝ] F) :
    ∫ y, outer y y ∂(ρ.map T) = ∫ x, outer (T x) (T x) ∂ρ := by
  have hc : Continuous (fun y : F => outer y y) :=
    continuous_outer.comp (continuous_id.prodMk continuous_id)
  exact integral_map T.measurable.aemeasurable hc.aestronglyMeasurable

lemma pi_map_eq (ρ : Measure H) [IsProbabilityMeasure ρ] {F : Type*} [MeasurableSpace F]
    (T : H → F) (hT : Measurable T) (n : ℕ) :
    (Measure.pi fun _ : Fin n => ρ).map (fun u i => T (u i)) =
      Measure.pi fun _ : Fin n => ρ.map T := by
  haveI : IsProbabilityMeasure (ρ.map T) := Measure.isProbabilityMeasure_map hT.aemeasurable
  exact Measure.pi_map_pi (fun _ => hT.aemeasurable)
end Maps

section StdGauss
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma std_map_inner (v : E) :
    (stdGaussian E).map (fun x => ⟪v, x⟫_ℝ) = gaussianReal 0 (‖v‖ ^ 2).toNNReal := by
  have h := IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) (innerSL ℝ v)
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm] at h
  simpa [innerSL_apply_apply] using h

lemma std_gauss_cov (β : ℝ) :
    IsGaussianWithCov ((stdGaussian E).map (fun x => β • x))
      ((β ^ 2) • ContinuousLinearMap.id ℝ E) := by
  have hm : Measurable (fun x : E => β • x) := by fun_prop
  refine ⟨Measure.isProbabilityMeasure_map hm.aemeasurable, fun h => ?_⟩
  have hi : Measurable (fun z : E => ⟪z, h⟫_ℝ) := by fun_prop
  rw [Measure.map_map hi hm]
  have e : (fun z : E => ⟪z, h⟫_ℝ) ∘ (fun x => β • x) = fun x => ⟪β • h, x⟫_ℝ := by
    funext x; simp [real_inner_smul_left, real_inner_smul_right, real_inner_comm]
  rw [e, std_map_inner]
  congr 2
  rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

lemma std_sq_norm :
    ∫ x, ‖x‖ ^ 2 ∂(stdGaussian E) = Module.finrank ℝ E := by
  let b := stdOrthonormalBasis ℝ E
  have hint : ∀ i, Integrable (fun x : E => ⟪b i, x⟫_ℝ ^ 2) (stdGaussian E) := by
    intro i
    have := (IsGaussian.memLp_two_id (μ := stdGaussian E)).continuousLinearMap_comp (innerSL ℝ (b i))
    simpa [innerSL_apply_apply] using this.integrable_sq
  have e1 : (fun x : E => ‖x‖ ^ 2) = fun x => ∑ i, ⟪b i, x⟫_ℝ ^ 2 := by
    funext x; rw [b.sum_sq_inner_right]
  rw [e1, integral_finset_sum _ (fun i _ => hint i)]
  have e2 : ∀ i, ∫ x, ⟪b i, x⟫_ℝ ^ 2 ∂(stdGaussian E) = 1 := by
    intro i
    have hv := variance_dual_stdGaussian (E := E) (innerSL ℝ (b i))
    rw [innerSL_apply_norm, b.orthonormal.1 i, one_pow] at hv
    rw [variance_of_integral_eq_zero (innerSL ℝ (b i)).continuous.measurable.aemeasurable
      (integral_strongDual_stdGaussian _)] at hv
    simpa [innerSL_apply_apply] using hv
  simp only [e2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

end StdGauss

lemma bil {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (ρ : Measure E) (hf2 : Integrable (fun x : E => ‖x‖ ^ 2) ρ) (u v : E) :
    ⟪u, (∫ x, outer x x ∂ρ) v⟫_ℝ = ∫ x, ⟪u, x⟫_ℝ * ⟪v, x⟫_ℝ ∂ρ := by
  have hint : Integrable (fun x : E => outer x x) ρ := by
    have hm : AEStronglyMeasurable (fun x : E => outer x x) ρ :=
      (continuous_outer.comp (continuous_id.prodMk continuous_id)).aestronglyMeasurable
    refine hf2.mono' hm (Filter.Eventually.of_forall fun x => ?_)
    exact (norm_outer_le _ _).trans (by rw [sq])
  rw [ContinuousLinearMap.integral_apply hint]
  have hi : Integrable (fun x : E => outer x x v) ρ :=
    (ContinuousLinearMap.apply ℝ E v).integrable_comp hint
  rw [← integral_inner hi]
  congr 1; funext x
  rw [outer_apply', inner_smul_right, real_inner_comm v x, mul_comm]

end UniformKIV.Z71
open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory UniformKIV
namespace UniformKIV.Z71

lemma proj_sum {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] (μ : Measure A) (κ : Measure B)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure κ] {f : A → ℝ} {g : B → ℝ}
    (hf : Measurable f) (hg : Measurable g) {v1 v2 : NNReal}
    (h1 : μ.map f = gaussianReal 0 v1) (h2 : κ.map g = gaussianReal 0 v2) :
    (μ.prod κ).map (fun p => f p.1 + g p.2) = gaussianReal 0 (v1 + v2) := by
  have e : (fun p : A × B => f p.1 + g p.2) = (fun q : ℝ × ℝ => q.1 + q.2) ∘ Prod.map f g := rfl
  rw [e, ← Measure.map_map (by fun_prop) (hf.prodMap hg), ← Measure.map_prod_map _ _ hf hg, h1, h2]
  have := gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := v1) (v₂ := v2)
  rw [add_zero] at this
  rw [← this]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma sum_gauss {ν : Measure E} {C : E →L[ℝ] E} (hν : IsGaussianWithCov ν C)
    (hC : ∀ h, 0 ≤ ⟪h, C h⟫_ℝ) (β : ℝ) :
    IsGaussianWithCov ((ν.prod (stdGaussian E)).map (fun p => p.1 + β • p.2))
      (C + (β ^ 2) • ContinuousLinearMap.id ℝ E) := by
  haveI := hν.1
  have hm : Measurable (fun p : E × E => p.1 + β • p.2) := by fun_prop
  refine ⟨Measure.isProbabilityMeasure_map hm.aemeasurable, fun h => ?_⟩
  have hi : Measurable (fun z : E => ⟪z, h⟫_ℝ) := by fun_prop
  rw [Measure.map_map hi hm]
  have e : (fun z : E => ⟪z, h⟫_ℝ) ∘ (fun p : E × E => p.1 + β • p.2) =
      fun p => (fun z : E => ⟪z, h⟫_ℝ) p.1 + (fun w : E => ⟪β • h, w⟫_ℝ) p.2 := by
    funext p
    simp only [Function.comp_apply]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm p.2 h]
  rw [e, proj_sum ν (stdGaussian E) hi (by fun_prop) (hν.2 h) (std_map_inner (β • h))]
  congr 1
  rw [← Real.toNNReal_add (hC h) (sq_nonneg _)]
  congr 1
  rw [ContinuousLinearMap.add_apply, inner_add_right, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs]


variable {m : ℕ}

lemma measurable_join : Measurable (join (m := m)) := continuous_join.measurable

lemma join_gauss {Φ : Measure (EuclideanSpace ℝ (Fin m))} {C' : EuclideanSpace ℝ (Fin m) →L[ℝ]
    EuclideanSpace ℝ (Fin m)} (hΦ : IsGaussianWithCov Φ C') (hC' : ∀ h, 0 ≤ ⟪h, C' h⟫_ℝ) (w : NNReal)
    {C : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))}
    (hC : ∀ h, ⟪h, C h⟫_ℝ = ⟪initL m h, C' (initL m h)⟫_ℝ + h (Fin.last m) ^ 2 * w) :
    IsGaussianWithCov ((Φ.prod (gaussianReal 0 w)).map join) C := by
  haveI := hΦ.1
  refine ⟨Measure.isProbabilityMeasure_map measurable_join.aemeasurable, fun h => ?_⟩
  have hi : Measurable (fun z : EuclideanSpace ℝ (Fin (m + 1)) => ⟪z, h⟫_ℝ) := by fun_prop
  rw [Measure.map_map hi measurable_join]
  have e : (fun z : EuclideanSpace ℝ (Fin (m + 1)) => ⟪z, h⟫_ℝ) ∘ join =
      fun p => (fun z : EuclideanSpace ℝ (Fin m) => ⟪z, initL m h⟫_ℝ) p.1 +
        (fun s : ℝ => s * h (Fin.last m)) p.2 := by
    funext p; simp only [Function.comp_apply]; rw [inner_join]
  have h2 : (gaussianReal 0 w).map (fun s : ℝ => s * h (Fin.last m)) =
      gaussianReal 0 (⟨h (Fin.last m) ^ 2, sq_nonneg _⟩ * w) := by
    rw [gaussianReal_map_mul_const, mul_zero]; rfl
  rw [e, proj_sum Φ (gaussianReal 0 w) (by fun_prop) (by fun_prop) (hΦ.2 (initL m h)) h2]
  congr 1
  ext
  rw [hC]
  have h0 : 0 ≤ ⟪initL m h, C' (initL m h)⟫_ℝ := hC' _
  have h1 : 0 ≤ h (Fin.last m) ^ 2 * (w : ℝ) := by positivity
  rw [Real.coe_toNNReal _ (add_nonneg h0 h1)]
  simp [Real.coe_toNNReal _ h0]
  rfl

lemma std_marg :
    (stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))).map (initL m) =
      stdGaussian (EuclideanSpace ℝ (Fin m)) := by
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_apply, integral_map (initL m).measurable.aemeasurable (by fun_prop),
    charFun_stdGaussian]
  have e : ∀ x : EuclideanSpace ℝ (Fin (m + 1)), ⟪initL m x, t⟫_ℝ = ⟪x, join (t, 0)⟫_ℝ := by
    intro x; rw [real_inner_comm (join (t, 0)) x, inner_join]; simp [real_inner_comm]
  simp_rw [e]
  rw [← charFun_apply, charFun_stdGaussian, norm_join_zero]

lemma marg_law (ρ : Measure (EuclideanSpace ℝ (Fin (m + 1)))) [IsProbabilityMeasure ρ] (n : ℕ)
    (β : ℝ) :
    (((Measure.pi fun _ : Fin n => ρ).prod (stdGaussian (EuclideanSpace ℝ (Fin (m + 1))))).map
      (fun p => (Real.sqrt n)⁻¹ • ∑ i, p.1 i + β • p.2)).map (initL m) =
    ((Measure.pi fun _ : Fin n => ρ.map (initL m)).prod
      (stdGaussian (EuclideanSpace ℝ (Fin m)))).map
      (fun p => (Real.sqrt n)⁻¹ • ∑ i, p.1 i + β • p.2) := by
  have hf : Measurable (fun p : (Fin n → EuclideanSpace ℝ (Fin (m + 1))) ×
      EuclideanSpace ℝ (Fin (m + 1)) => (Real.sqrt n)⁻¹ • ∑ i, p.1 i + β • p.2) := by fun_prop
  have hf' : Measurable (fun p : (Fin n → EuclideanSpace ℝ (Fin m)) ×
      EuclideanSpace ℝ (Fin m) => (Real.sqrt n)⁻¹ • ∑ i, p.1 i + β • p.2) := by fun_prop
  have hu : Measurable (fun u : Fin n → EuclideanSpace ℝ (Fin (m + 1)) => fun i => initL m (u i)) :=
    by fun_prop
  rw [Measure.map_map (initL m).measurable hf]
  have e : (initL m) ∘ (fun p : (Fin n → EuclideanSpace ℝ (Fin (m + 1))) ×
      EuclideanSpace ℝ (Fin (m + 1)) => (Real.sqrt n)⁻¹ • ∑ i, p.1 i + β • p.2) =
      (fun p : (Fin n → EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) =>
        (Real.sqrt n)⁻¹ • ∑ i, p.1 i + β • p.2) ∘
      Prod.map (fun u : Fin n → EuclideanSpace ℝ (Fin (m + 1)) => fun i => initL m (u i))
        (initL m) := by
    funext p; simp [map_sum]
  rw [e, ← Measure.map_map hf' (hu.prodMap (initL m).measurable),
    ← Measure.map_prod_map _ _ hu (initL m).measurable, pi_map_eq ρ _ (initL m).measurable n,
    std_marg]


lemma int_of_bdd {k : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ρ] {a : ℝ}
    (hb : ∀ᵐ x ∂ρ, ‖x‖ ≤ a) (g : EuclideanSpace ℝ (Fin k) → ℝ) (hg : Continuous g) (K : ℝ)
    (hK : ∀ x, ‖x‖ ≤ a → |g x| ≤ K) : Integrable g ρ :=
  (integrable_const K).mono' hg.aestronglyMeasurable (hb.mono fun x hx => by
    rw [Real.norm_eq_abs]; exact hK x hx)

lemma coord_le {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) (i : Fin k) : |x i| ≤ ‖x‖ := by
  have := PiLp.norm_apply_le x i
  simpa [Real.norm_eq_abs] using this

lemma cov_split (ρ : Measure (EuclideanSpace ℝ (Fin (m + 1)))) [IsProbabilityMeasure ρ] {a : ℝ}
    (hb : ∀ᵐ x ∂ρ, ‖x‖ ≤ a)
    (horth : ∀ i j : Fin (m + 1), i ≠ j → ∫ x, x i * x j ∂ρ = 0)
    (h : EuclideanSpace ℝ (Fin (m + 1))) :
    ∫ x, ⟪h, x⟫_ℝ ^ 2 ∂ρ = ∫ x, ⟪initL m h, initL m x⟫_ℝ ^ 2 ∂ρ +
      h (Fin.last m) ^ 2 * ∫ x, x (Fin.last m) ^ 2 ∂ρ := by
  set h' := initL m h
  set c := h (Fin.last m)
  have hA : Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) => ⟪h', initL m x⟫_ℝ ^ 2) ρ := by
    refine int_of_bdd ρ hb _ (by fun_prop) ((‖h'‖ * |a|) ^ 2) fun x hx => ?_
    rw [abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    calc |⟪h', initL m x⟫_ℝ| ≤ ‖h'‖ * ‖initL m x‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖h'‖ * |a| := mul_le_mul_of_nonneg_left
          ((norm_initL_le x).trans (hx.trans (le_abs_self a))) (norm_nonneg _)
  have hB : Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) =>
      ⟪h', initL m x⟫_ℝ * x (Fin.last m)) ρ := by
    refine int_of_bdd ρ hb _ (by fun_prop) (‖h'‖ * |a| * |a|) fun x hx => ?_
    rw [abs_mul]
    have h1 : |⟪h', initL m x⟫_ℝ| ≤ ‖h'‖ * |a| :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          ((norm_initL_le x).trans (hx.trans (le_abs_self a))) (norm_nonneg _))
    have h2 : |x (Fin.last m)| ≤ |a| := (coord_le x _).trans (hx.trans (le_abs_self a))
    exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  have hC : Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) => x (Fin.last m) ^ 2) ρ := by
    refine int_of_bdd ρ hb _ (by fun_prop) (|a| ^ 2) fun x hx => ?_
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((coord_le x _).trans (hx.trans (le_abs_self a))) 2
  have hcross : ∫ x, ⟪h', initL m x⟫_ℝ * x (Fin.last m) ∂ρ = 0 := by
    have e : (fun x : EuclideanSpace ℝ (Fin (m + 1)) => ⟪h', initL m x⟫_ℝ * x (Fin.last m)) =
        fun x => ∑ i : Fin m, h' i * (x (Fin.castSucc i) * x (Fin.last m)) := by
      funext x
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, initL_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [e, integral_finset_sum]
    · refine Finset.sum_eq_zero fun i _ => ?_
      rw [integral_const_mul, horth _ _ (Fin.castSucc_lt_last i).ne, mul_zero]
    · intro i _
      refine Integrable.const_mul ?_ _
      refine int_of_bdd ρ hb _ (by fun_prop) (|a| * |a|) fun x hx => ?_
      rw [abs_mul]
      exact mul_le_mul ((coord_le x _).trans (hx.trans (le_abs_self a)))
        ((coord_le x _).trans (hx.trans (le_abs_self a))) (abs_nonneg _) (abs_nonneg _)
  have e : (fun x : EuclideanSpace ℝ (Fin (m + 1)) => ⟪h, x⟫_ℝ ^ 2) = fun x =>
      ⟪h', initL m x⟫_ℝ ^ 2 + 2 * c * (⟪h', initL m x⟫_ℝ * x (Fin.last m)) +
        c ^ 2 * x (Fin.last m) ^ 2 := by
    funext x; rw [inner_split]; ring
  rw [e]
  have i1 : Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) => ⟪h', initL m x⟫_ℝ ^ 2 +
      2 * c * (⟪h', initL m x⟫_ℝ * x (Fin.last m))) ρ := hA.add (hB.const_mul _)
  rw [integral_add i1 (hC.const_mul _), integral_add hA (hB.const_mul _), integral_const_mul,
    integral_const_mul, hcross]
  ring


lemma quad_split {k : ℕ} (C : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) (β : ℝ)
    (h : EuclideanSpace ℝ (Fin k)) :
    ⟪h, (C + (β ^ 2) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k))) h⟫_ℝ =
      ⟪h, C h⟫_ℝ + β ^ 2 * ‖h‖ ^ 2 := by
  rw [ContinuousLinearMap.add_apply, inner_add_right, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, real_inner_smul_right, real_inner_self_eq_norm_sq]

lemma phi_split (ρ : Measure (EuclideanSpace ℝ (Fin (m + 1)))) [IsProbabilityMeasure ρ] {a : ℝ}
    (hb : ∀ᵐ x ∂ρ, ‖x‖ ≤ a)
    (horth : ∀ i j : Fin (m + 1), i ≠ j → ∫ x, x i * x j ∂ρ = 0)
    (ν : Measure (EuclideanSpace ℝ (Fin (m + 1)))) (hν : IsGaussianWithCov ν (∫ x, outer x x ∂ρ))
    (β : ℝ) :
    (ν.prod (stdGaussian (EuclideanSpace ℝ (Fin (m + 1))))).map (fun p => p.1 + β • p.2) =
      ((((ν.map (initL m)).prod (stdGaussian (EuclideanSpace ℝ (Fin m)))).map
        (fun p => p.1 + β • p.2)).prod
        (gaussianReal 0 (∫ x, x (Fin.last m) ^ 2 ∂ρ + β ^ 2).toNNReal)).map join := by
  have hint := bdd_int ρ hb
  have hq : ∀ h, ⟪h, (∫ x, outer x x ∂ρ) h⟫_ℝ = ∫ x, ⟪h, x⟫_ℝ ^ 2 ∂ρ := fun h =>
    quad ρ (fun x => x) aestronglyMeasurable_id hint.2 h
  have hm2 : Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) => ‖initL m x‖ ^ 2) ρ := by
    refine hint.2.mono' ((initL m).continuous.norm.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_pow, abs_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_initL_le x) 2
  have hq' : ∀ h, ⟪h, (∫ x, outer (initL m x) (initL m x) ∂ρ) h⟫_ℝ =
      ∫ x, ⟪h, initL m x⟫_ℝ ^ 2 ∂ρ := fun h =>
    quad ρ (fun x => initL m x) (initL m).continuous.aestronglyMeasurable hm2 h
  have hC : ∀ h, 0 ≤ ⟪h, (∫ x, outer x x ∂ρ) h⟫_ℝ := fun h => by
    rw [hq]; exact integral_nonneg fun x => sq_nonneg _
  have hC' : ∀ h, 0 ≤ ⟪h, (∫ x, outer (initL m x) (initL m x) ∂ρ) h⟫_ℝ := fun h => by
    rw [hq']; exact integral_nonneg fun x => sq_nonneg _
  have hν' := gauss_map ρ (fun x => x) aestronglyMeasurable_id hint.2 ν hν (initL m)
  have hL := sum_gauss hν hC β
  have hΦ := sum_gauss hν' hC' β
  have hw : 0 ≤ ∫ x, x (Fin.last m) ^ 2 ∂ρ + β ^ 2 :=
    add_nonneg (integral_nonneg fun x => sq_nonneg _) (sq_nonneg _)
  have hR := join_gauss hΦ (fun h => by
      rw [quad_split]; exact add_nonneg (hC' h) (by positivity))
    (∫ x, x (Fin.last m) ^ 2 ∂ρ + β ^ 2).toNNReal
    (C := (∫ x, outer x x ∂ρ) + (β ^ 2) • ContinuousLinearMap.id ℝ _) (fun h => by
      rw [quad_split, quad_split, hq, hq', cov_split ρ hb horth h, norm_sq_split h,
        Real.coe_toNNReal _ hw]
      ring)
  exact gauss_unique hL hR


lemma prod_real_left {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {s : Set (α × β)}
    (hs : MeasurableSet s) : ((μ.prod ν) s).toReal = ∫ x, (ν (Prod.mk x ⁻¹' s)).toReal ∂μ := by
  rw [Measure.prod_apply hs, integral_toReal (measurable_measure_prodMk_left hs).aemeasurable
    (ae_of_all _ fun x => measure_lt_top _ _)]

lemma prod_real_right {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {s : Set (α × β)}
    (hs : MeasurableSet s) :
    ((μ.prod ν) s).toReal = ∫ y, (μ ((fun x => (x, y)) ⁻¹' s)).toReal ∂ν := by
  rw [Measure.prod_apply_symm hs, integral_toReal (measurable_measure_prodMk_right hs).aemeasurable
    (ae_of_all _ fun x => measure_lt_top _ _)]

lemma isCompact_box {k : ℕ} (R : Fin k → ℝ) :
    IsCompact {v : EuclideanSpace ℝ (Fin k) | ∀ j, |v j| ≤ R j} := by
  have e : {v : EuclideanSpace ℝ (Fin k) | ∀ j, |v j| ≤ R j} =
      (WithLp.toLp 2) '' (Set.pi Set.univ fun j => Set.Icc (-R j) (R j)) := by
    ext v; constructor
    · intro hv
      exact ⟨WithLp.ofLp v, fun j _ => abs_le.1 (hv j), rfl⟩
    · rintro ⟨w, hw, rfl⟩ j
      exact abs_le.2 (hw j (Set.mem_univ _))
  rw [e]
  exact (isCompact_univ_pi fun j => isCompact_Icc).image (PiLp.continuous_toLp 2 _)

/-- The set `{(x', t) : ∃ s, (x', s) ∈ X, |t - s| ≤ ε}`. -/
def Yset (X : Set (EuclideanSpace ℝ (Fin (m + 1)))) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin m) × ℝ) :=
  (fun q : EuclideanSpace ℝ (Fin (m + 1)) × ℝ => (initL m q.1, q.1 (Fin.last m) + q.2)) ''
    (X ×ˢ Set.Icc (-ε) ε)

lemma mem_Yset {X : Set (EuclideanSpace ℝ (Fin (m + 1)))} {ε : ℝ}
    (p : EuclideanSpace ℝ (Fin m) × ℝ) :
    p ∈ Yset X ε ↔ ∃ s, join (p.1, s) ∈ X ∧ |p.2 - s| ≤ ε := by
  constructor
  · rintro ⟨⟨x, r⟩, ⟨hx, hr⟩, rfl⟩
    refine ⟨x (Fin.last m), by rw [join_init]; exact hx, ?_⟩
    simp only [add_sub_cancel_left]
    exact abs_le.2 hr
  · rintro ⟨s, hs, hp⟩
    refine ⟨(join (p.1, s), p.2 - s), ⟨hs, abs_le.1 hp⟩, ?_⟩
    simp

lemma isCompact_Yset {X : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hX : IsCompact X) (ε : ℝ) :
    IsCompact (Yset X ε) :=
  (hX.prod isCompact_Icc).image (by fun_prop)

/-- The set `{(x', t) : ∃ u, |x' - u|_∞ ≤ δ, (u, t) ∈ Y}`. -/
def Zset (Y : Set (EuclideanSpace ℝ (Fin m) × ℝ)) (δ : ℝ) : Set (EuclideanSpace ℝ (Fin m) × ℝ) :=
  (fun q : (EuclideanSpace ℝ (Fin m) × ℝ) × EuclideanSpace ℝ (Fin m) => (q.1.1 + q.2, q.1.2)) ''
    (Y ×ˢ {v | ∀ j, |v j| ≤ δ})

lemma mem_Zset {Y : Set (EuclideanSpace ℝ (Fin m) × ℝ)} {δ : ℝ}
    (p : EuclideanSpace ℝ (Fin m) × ℝ) :
    p ∈ Zset Y δ ↔ ∃ u, (u, p.2) ∈ Y ∧ ∀ j, |p.1 j - u j| ≤ δ := by
  constructor
  · rintro ⟨⟨⟨u, t⟩, v⟩, ⟨hu, hv⟩, rfl⟩
    refine ⟨u, hu, fun j => ?_⟩
    simpa using hv j
  · rintro ⟨u, hu, hp⟩
    refine ⟨((u, p.2), p.1 - u), ⟨hu, fun j => ?_⟩, ?_⟩
    · simpa using hp j
    · simp

lemma isCompact_Zset {Y : Set (EuclideanSpace ℝ (Fin m) × ℝ)} (hY : IsCompact Y) (δ : ℝ) :
    IsCompact (Zset Y δ) :=
  (hY.prod (isCompact_box fun _ => δ)).image (by fun_prop)

end UniformKIV.Z71
open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory UniformKIV

namespace UniformKIV.Z71

lemma law_prob {k n : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ρ] (β : ℝ) :
    IsProbabilityMeasure (((Measure.pi fun _ : Fin n => ρ).prod
      (stdGaussian (EuclideanSpace ℝ (Fin k)))).map
      (fun p => (Real.sqrt n)⁻¹ • ∑ i, p.1 i + β • p.2)) :=
  Measure.isProbabilityMeasure_map (by fun_prop)

lemma gl_prob {k : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ν] (β : ℝ) :
    IsProbabilityMeasure ((ν.prod (stdGaussian (EuclideanSpace ℝ (Fin k)))).map
      (fun p => p.1 + β • p.2)) :=
  Measure.isProbabilityMeasure_map (by fun_prop)

lemma toReal_le_one' {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (s : Set α) : (μ s).toReal ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)

lemma int_sec {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    [IsProbabilityMeasure μ] (ν : Measure β) [IsProbabilityMeasure ν] {s : Set (α × β)}
    (hs : MeasurableSet s) : Integrable (fun y => (μ ((fun x => (x, y)) ⁻¹' s)).toReal) ν :=
  (integrable_const (1 : ℝ)).mono' (measurable_measure_prodMk_right hs).ennreal_toReal.aestronglyMeasurable
    (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]; exact toReal_le_one' μ _)

lemma mono_eps {d τ L : ℝ} (hd : 0 ≤ d) (hτ : 0 ≤ τ) (hL : 0 ≤ L) (m : ℕ) :
    d * (m : ℝ) * Real.sqrt m * τ * L ≤
      d * ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) * τ * L := by
  have h1 : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
  have h2 : Real.sqrt m ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_le_sqrt h1
  have h3 : (m : ℝ) * Real.sqrt m ≤ ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) :=
    mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
  have := mul_le_mul_of_nonneg_left h3 hd
  have h4 : 0 ≤ τ * L := mul_nonneg hτ hL
  calc d * (m : ℝ) * Real.sqrt m * τ * L = (d * ((m : ℝ) * Real.sqrt m)) * (τ * L) := by ring
    _ ≤ (d * (((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ))) * (τ * L) :=
        mul_le_mul_of_nonneg_right this h4
    _ = _ := by ring

end UniformKIV.Z71

open UniformKIV.Z71 in
theorem solution :
    ∃ c1 c2 c3 c4 : ℝ, 0 < c1 ∧ 0 < c2 ∧ 0 < c3 ∧ 0 < c4 ∧
      ∀ (k : ℕ) (ρ : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ρ] (a : ℝ),
      0 < a → (∀ᵐ x ∂ρ, ‖x‖ ≤ a) → ∫ x, x ∂ρ = 0 →
      (∀ i j : Fin k, i ≠ j → ∫ x, x i * x j ∂ρ = 0) →
      (∀ i j : Fin k, i ≤ j → ∫ x, x j ^ 2 ∂ρ ≤ ∫ x, x i ^ 2 ∂ρ) →
      ∀ ν : Measure (EuclideanSpace ℝ (Fin k)), IsGaussianWithCov ν (∫ x, outer x x ∂ρ) →
      ∀ n : ℕ, 1 ≤ n → a / Real.sqrt n ≤ c1 / k → a / Real.sqrt n ≤ Real.exp (-1) →
      ∀ β : ℝ, c2 * (k : ℝ) ^ 3 * (a / Real.sqrt n) ^ 2 * |Real.log (a / Real.sqrt n)| ≤ β ^ 2 →
      ∀ X : Set (EuclideanSpace ℝ (Fin k)), IsClosed X →
        (∀ x ∈ X, ∀ j, |x j| ≤ 2 * Real.sqrt (∫ y, y j ^ 2 ∂ρ + β ^ 2) *
          Real.sqrt |Real.log (a / Real.sqrt n)|) →
        ((((Measure.pi fun _ : Fin n => ρ).prod (stdGaussian (EuclideanSpace ℝ (Fin k)))).map
            (fun p => (Real.sqrt n)⁻¹ • ∑ i, p.1 i + β • p.2)) X).toReal ≤
          (((ν.prod (stdGaussian (EuclideanSpace ℝ (Fin k)))).map (fun p => p.1 + β • p.2))
            {y | ∃ u ∈ X, ∀ j, |y j - u j| ≤
              c3 * (k : ℝ) * Real.sqrt k * (a / Real.sqrt n) * |Real.log (a / Real.sqrt n)|}).toReal +
            c4 * (k : ℝ) * (a / Real.sqrt n) := by
  obtain ⟨d1, d2, d3, d4, hd1, hd2, hd3, hd4, H⟩ := UniformKIV.zaitsev_lemma_6_2
  refine ⟨d1, d2, d3, d4, hd1, hd2, hd3, hd4, ?_⟩
  have key : ∀ k : ℕ, ∀ (ρ : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ρ] (a : ℝ),
      0 < a → (∀ᵐ x ∂ρ, ‖x‖ ≤ a) → ∫ x, x ∂ρ = 0 →
      (∀ i j : Fin k, i ≠ j → ∫ x, x i * x j ∂ρ = 0) →
      (∀ i j : Fin k, i ≤ j → ∫ x, x j ^ 2 ∂ρ ≤ ∫ x, x i ^ 2 ∂ρ) →
      ∀ ν : Measure (EuclideanSpace ℝ (Fin k)), IsGaussianWithCov ν (∫ x, outer x x ∂ρ) →
      ∀ n : ℕ, 1 ≤ n → (k ≠ 0 → a / Real.sqrt n ≤ d1 / k) → a / Real.sqrt n ≤ Real.exp (-1) →
      ∀ β : ℝ, d2 * (k : ℝ) ^ 3 * (a / Real.sqrt n) ^ 2 * |Real.log (a / Real.sqrt n)| ≤ β ^ 2 →
      ∀ X : Set (EuclideanSpace ℝ (Fin k)), IsClosed X →
        (∀ x ∈ X, ∀ j, |x j| ≤ 2 * Real.sqrt (∫ y, y j ^ 2 ∂ρ + β ^ 2) *
          Real.sqrt |Real.log (a / Real.sqrt n)|) →
        ((((Measure.pi fun _ : Fin n => ρ).prod (stdGaussian (EuclideanSpace ℝ (Fin k)))).map
            (fun p => (Real.sqrt n)⁻¹ • ∑ i, p.1 i + β • p.2)) X).toReal ≤
          (((ν.prod (stdGaussian (EuclideanSpace ℝ (Fin k)))).map (fun p => p.1 + β • p.2))
            {y | ∃ u ∈ X, ∀ j, |y j - u j| ≤
              d3 * (k : ℝ) * Real.sqrt k * (a / Real.sqrt n) * |Real.log (a / Real.sqrt n)|}).toReal +
            d4 * (k : ℝ) * (a / Real.sqrt n) := by
    intro k
    induction k with
    | zero =>
      intro ρ _ a ha hb hmean horth hmono ν hν n hn _ he β hβ X hX hXP
      haveI := hν.1
      haveI := law_prob (n := n) ρ β
      haveI := gl_prob ν β
      rcases X.eq_empty_or_nonempty with h | ⟨x0, hx0⟩
      · subst h
        simp only [measure_empty, ENNReal.toReal_zero, Nat.cast_zero, mul_zero, zero_mul, add_zero]
        exact ENNReal.toReal_nonneg
      · have hall : ∀ y : EuclideanSpace ℝ (Fin 0), y ∈ {y : EuclideanSpace ℝ (Fin 0) |
            ∃ u ∈ X, ∀ j, |y j - u j| ≤
              d3 * ((0 : ℕ) : ℝ) * Real.sqrt ((0 : ℕ) : ℝ) * (a / Real.sqrt n) *
                |Real.log (a / Real.sqrt n)|} := fun y => ⟨x0, hx0, fun j => j.elim0⟩
        rw [Set.eq_univ_of_forall hall, measure_univ]
        simp only [ENNReal.toReal_one, Nat.cast_zero, mul_zero, zero_mul, add_zero]
        exact toReal_le_one' _ _
    | succ m ih =>
      intro ρ _ a ha hb hmean horth hmono ν hν n hn h1 he β hβ X hX hXP
      haveI := hν.1
      have hnr : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
      have hτ : 0 < a / Real.sqrt n := div_pos ha hnr
      have hL : 0 ≤ |Real.log (a / Real.sqrt n)| := abs_nonneg _
      have hXc : IsCompact X := (isCompact_box _).of_isClosed_subset hX (fun x hx => hXP x hx)
      have hc := H m ρ a ha hb hmean horth hmono n hn (h1 (Nat.succ_ne_zero m)) he β hβ X hX hXP
      set τ := a / Real.sqrt n with hτdef
      set L := |Real.log τ| with hLdef
      set ε := d3 * ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) * τ * L with hεdef
      set δ := d3 * (m : ℝ) * Real.sqrt m * τ * L with hδdef
      have hδε : δ ≤ ε := mono_eps hd3.le hτ.le hL m
      set W := gaussianReal 0 (∫ y, y (Fin.last m) ^ 2 ∂ρ + β ^ 2).toNNReal with hWdef
      set ρ' := ρ.map (initL m) with hρ'def
      haveI : IsProbabilityMeasure ρ' :=
        Measure.isProbabilityMeasure_map (initL m).measurable.aemeasurable
      set F' := ((Measure.pi fun _ : Fin n => ρ').prod (stdGaussian (EuclideanSpace ℝ (Fin m)))).map
        (fun p => (Real.sqrt n)⁻¹ • ∑ i, p.1 i + β • p.2) with hF'def
      haveI : IsProbabilityMeasure F' := law_prob ρ' β
      have hF' := marg_law ρ n β
      set ν' := ν.map (initL m) with hν'def
      haveI : IsProbabilityMeasure ν' :=
        Measure.isProbabilityMeasure_map (initL m).measurable.aemeasurable
      set Φ' := (ν'.prod (stdGaussian (EuclideanSpace ℝ (Fin m)))).map (fun p => p.1 + β • p.2)
        with hΦ'def
      haveI : IsProbabilityMeasure Φ' := gl_prob ν' β
      set Y := Yset X ε with hYdef
      have hYc : IsCompact Y := isCompact_Yset hXc ε
      have hYm : MeasurableSet Y := hYc.isClosed.measurableSet
      set Z := Zset Y δ with hZdef
      have hZm : MeasurableSet Z := (isCompact_Zset hYc δ).isClosed.measurableSet
      -- Step 1: the integral in Lemma 6.2 as a product measure
      have hsec : ∀ x : EuclideanSpace ℝ (Fin (m + 1)),
          {t | ∃ s : ℝ, WithLp.toLp 2 (Function.update (WithLp.ofLp x) (Fin.last m) s) ∈ X ∧
            |t - s| ≤ ε} = Prod.mk (initL m x) ⁻¹' Y := by
        intro x; ext t
        simp only [Set.mem_setOf_eq, Set.mem_preimage, hYdef, mem_Yset, update_eq_join]
      simp only [hsec] at hc
      have hI1 : ∫ x, (W (Prod.mk (initL m x) ⁻¹' Y)).toReal
          ∂(((Measure.pi fun _ : Fin n => ρ).prod
            (stdGaussian (EuclideanSpace ℝ (Fin (m + 1))))).map
            (fun p => (Real.sqrt n)⁻¹ • ∑ i, p.1 i + β • p.2)) = ((F'.prod W) Y).toReal := by
        rw [prod_real_left F' W hYm, hF'def, ← hF', integral_map (initL m).measurable.aemeasurable
          (measurable_measure_prodMk_left hYm).ennreal_toReal.aestronglyMeasurable]
      rw [hI1, prod_real_right F' W hYm] at hc
      -- Step 2: the induction hypothesis on each section
      have hcoord2 : ∀ j : Fin m, ∫ y, y j ^ 2 ∂ρ' = ∫ x, x (Fin.castSucc j) ^ 2 ∂ρ := fun j =>
        integral_map (initL m).measurable.aemeasurable (by fun_prop)
      have hcoord : ∀ i j : Fin m, ∫ y, y i * y j ∂ρ' =
          ∫ x, x (Fin.castSucc i) * x (Fin.castSucc j) ∂ρ := fun i j =>
        integral_map (initL m).measurable.aemeasurable (by fun_prop)
      have hint := bdd_int ρ hb
      have hb' : ∀ᵐ y ∂ρ', ‖y‖ ≤ a := by
        have := map_bdd ρ (initL m) (initL m).continuous hb (c := 1)
          (fun x => by rw [one_mul]; exact norm_initL_le x) zero_le_one
        simpa using this
      have hmean' : ∫ y, y ∂ρ' = 0 := map_mean ρ (initL m) hint.1 hmean
      have horth' : ∀ i j : Fin m, i ≠ j → ∫ y, y i * y j ∂ρ' = 0 := fun i j hij => by
        rw [hcoord]; exact horth _ _ (fun h => hij (Fin.castSucc_injective m h))
      have hmono' : ∀ i j : Fin m, i ≤ j → ∫ y, y j ^ 2 ∂ρ' ≤ ∫ y, y i ^ 2 ∂ρ' := fun i j hij => by
        rw [hcoord2, hcoord2]; exact hmono _ _ (Fin.castSucc_le_castSucc_iff.2 hij)
      have hν' : IsGaussianWithCov ν' (∫ y, outer y y ∂ρ') := by
        rw [map_cov ρ (initL m)]
        exact gauss_map ρ (fun x => x) aestronglyMeasurable_id hint.2 ν hν (initL m)
      have h1' : m ≠ 0 → τ ≤ d1 / m := fun hm => by
        refine (h1 (Nat.succ_ne_zero m)).trans ?_
        have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
        exact div_le_div_of_nonneg_left hd1.le hm0 (by push_cast; linarith)
      have hβ' : d2 * (m : ℝ) ^ 3 * τ ^ 2 * L ≤ β ^ 2 := by
        refine le_trans ?_ hβ
        have hm3 : (m : ℝ) ^ 3 ≤ ((m + 1 : ℕ) : ℝ) ^ 3 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (by push_cast; linarith) 3
        have h0 : 0 ≤ τ ^ 2 * L := by positivity
        have := mul_le_mul_of_nonneg_left hm3 hd2.le
        calc d2 * (m : ℝ) ^ 3 * τ ^ 2 * L = (d2 * (m : ℝ) ^ 3) * (τ ^ 2 * L) := by ring
          _ ≤ (d2 * ((m + 1 : ℕ) : ℝ) ^ 3) * (τ ^ 2 * L) := mul_le_mul_of_nonneg_right this h0
          _ = _ := by ring
      have hIH : ∀ t : ℝ, (F' ((fun x' => (x', t)) ⁻¹' Y)).toReal ≤
          (Φ' ((fun x' => (x', t)) ⁻¹' Z)).toReal + d4 * m * τ := by
        intro t
        have hcl : IsClosed ((fun x' : EuclideanSpace ℝ (Fin m) => (x', t)) ⁻¹' Y) :=
          hYc.isClosed.preimage (continuous_id.prodMk continuous_const)
        have hbox : ∀ x' ∈ (fun x' : EuclideanSpace ℝ (Fin m) => (x', t)) ⁻¹' Y, ∀ j,
            |x' j| ≤ 2 * Real.sqrt (∫ y, y j ^ 2 ∂ρ' + β ^ 2) * Real.sqrt L := by
          intro x' hx' j
          obtain ⟨s, hs, -⟩ := (mem_Yset (x', t)).1 hx'
          have := hXP _ hs (Fin.castSucc j)
          rw [join_castSucc] at this
          rw [hcoord2]; exact this
        have := ih ρ' a ha hb' hmean' horth' hmono' ν' hν' n hn h1' he β hβ' _ hcl hbox
        have hset : {y : EuclideanSpace ℝ (Fin m) | ∃ u ∈ (fun x' => (x', t)) ⁻¹' Y,
            ∀ j, |y j - u j| ≤ d3 * (m : ℝ) * Real.sqrt m * τ * L} =
            (fun x' => (x', t)) ⁻¹' Z := by
          ext y
          simp only [Set.mem_setOf_eq, Set.mem_preimage, hZdef, mem_Zset]
          constructor
          · rintro ⟨u, hu, hj⟩; exact ⟨u, hu, hj⟩
          · rintro ⟨u, hu, hj⟩; exact ⟨u, hu, hj⟩
        rw [hset] at this
        exact this
      -- Step 3: integrate over the last coordinate
      have hint2 : ∫ t, (F' ((fun x' => (x', t)) ⁻¹' Y)).toReal ∂W ≤
          ((Φ'.prod W) Z).toReal + d4 * m * τ := by
        rw [prod_real_right Φ' W hZm]
        have hiZ := int_sec Φ' W hZm
        calc ∫ t, (F' ((fun x' => (x', t)) ⁻¹' Y)).toReal ∂W
            ≤ ∫ t, ((Φ' ((fun x' => (x', t)) ⁻¹' Z)).toReal + d4 * m * τ) ∂W :=
              integral_mono (int_sec F' W hYm) (hiZ.add (integrable_const _)) hIH
          _ = _ := by
              rw [integral_add hiZ (integrable_const _), integral_const]
              simp
      -- Step 4: compare with the neighbourhood of X
      have hZsub : Z ⊆ join ⁻¹' {y : EuclideanSpace ℝ (Fin (m + 1)) |
          ∃ u ∈ X, ∀ j, |y j - u j| ≤ ε} := by
        rintro ⟨x', t⟩ hp
        obtain ⟨u, hu, hj⟩ := (mem_Zset (x', t)).1 hp
        obtain ⟨s, hs, hts⟩ := (mem_Yset (u, t)).1 hu
        refine ⟨join (u, s), hs, fun j => ?_⟩
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simpa using hts
        · simp only [join_castSucc]; exact (hj i).trans hδε
      have hsplit := phi_split ρ hb horth ν hν β
      have hfin : ((Φ'.prod W) Z).toReal ≤
          (((ν.prod (stdGaussian (EuclideanSpace ℝ (Fin (m + 1))))).map (fun p => p.1 + β • p.2))
            {y | ∃ u ∈ X, ∀ j, |y j - u j| ≤ ε}).toReal := by
        rw [hsplit]
        refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
        exact (measure_mono hZsub).trans (Measure.le_map_apply measurable_join.aemeasurable _)
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      have hsum : d4 * ((m + 1 : ℕ) : ℝ) * τ = d4 * m * τ + d4 * τ := by rw [hcast]; ring
      linarith
  intro k ρ _ a ha hb hmean horth hmono ν hν n hn h1 he β hβ X hX hXP
  exact key k ρ a ha hb hmean horth hmono ν hν n hn (fun _ => h1) he β hβ X hX hXP
