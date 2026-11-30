-- Prove2me | Definitions.hex_9f.hex_cc.Def_STOC2027BoolCSP_Approximation_WSC_Product
-- name    : STOC2027BoolCSP_Approximation_WSC_Product
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T16:31:59.357806+00:00
-- url     : https://prove2.me/theorems/9fccd5eb-ea17-4499-abb8-63ff1c7f6fc3
-- title:
--   Gaussian centered product inequality library (port of Mulgund's Lean formalization)
-- statement:
--   A ported library (namespace `WeakSimplex`) containing the Gaussian product machinery behind the centered product inequality of Mulgund (Theorem 4.1 of the mission source, Lemma 4.1 of Mulgund).
--
--   Its main results are:
--
--   1. **Centered product inequality, positive-definite case** (`WeakSimplex.centered_product_of_posDef`). If $R$ is an $m\times m$ positive-definite correlation matrix, $X\sim N(0,R)$, and $f_1,\dots,f_m:\mathbb R\to[0,\infty)$ are measurable, bounded and log-concave with $\mathbb E f_i(Z)>0$ and $\mathbb E[Zf_i(Z)]=0$ for $Z\sim N(0,1)$, then
--   $$\mathbb E\prod_{i=1}^m f_i(X_i)\ \ge\ \prod_{i=1}^m \mathbb E f_i(Z).$$
--   2. **Continuous factors, arbitrary correlation matrix** (`WeakSimplex.centered_product_of_continuous`): the same inequality for every positive semidefinite $R$ with unit diagonal when the $f_i$ are continuous.
--   3. The ingredients: the Prékopa–Leindler inequality and Prékopa's marginal theorem, the Šidák–Khatri symmetric rectangle inequality, the even layer-cake extension, the normalized self-convolution $Dh(u)=\int h(\tfrac{u+v}{\sqrt2})h(\tfrac{u-v}{\sqrt2})\,d\gamma_1(v)$ with the sum–difference deficit $Z_R(h)^2\ge Z_R(Dh)$, the dyadic central limit step, and the Gaussian regularization $(1-\varepsilon)R+\varepsilon I\to R$ in distribution.
--
--   These statements are the analytic core of the Gaussian rounding analysis: Bakshi's variational orthant bound (Proposition 4.2) and the uniform test-point estimate (Lemma 5.1) are derived from them.
--
--   **Formalization Note** The Lean code is a port of Mulgund's MIT-licensed formalization to Lean 4.33.1 / Mathlib `0df444a`; modules are concatenated in dependency order, and duplicated private helper names are suffixed with their module name. Coordinates live in `EuclideanSpace ℝ (Fin m)` and log-concavity is the strict-weight `ℝ≥0∞` predicate `WeakSimplex.IsLogConcave`.
-- source:
--   Mulgund, *Stochastic Domination of Gaussian Maxima: A Resolution of the Weak Simplex Conjecture*, arXiv:2607.14087v4, Appendix B (Lemmas B.1, B.3, B.4, Section B.4), pp. 26-31; Lean code ported from the MIT-licensed repository https://github.com/abhmul/weak-simplex-conjecture-lean (Copyright (c) 2026 Abhijeet Mulgund)

import Mathlib

/-! Ported from the MIT-licensed Lean formalization of A. Mulgund,
`weak-simplex-conjecture-lean` (https://github.com/abhmul/weak-simplex-conjecture-lean),
Copyright (c) 2026 Abhijeet Mulgund, adapted to Lean 4.33.1 / Mathlib 0df444a. -/

-- ===== module Solutions.WSC.Core.Finite =====
section

/-!
# Finite-dimensional helpers

This module is the narrow import boundary for finite sums and products used by the project.
The existing `Fin.sum_const` and `Fin.prod_const` lemmas are reused directly.
-/

namespace WeakSimplex

end WeakSimplex


end


-- ===== module Solutions.WSC.Core.Euclidean =====
section

/-!
# Euclidean coordinates and lower orthants

This module centralizes conversion between finite functions and Euclidean space and defines the
equal-threshold lower orthant.
-/

noncomputable section

namespace WeakSimplex

/-- The real Euclidean coordinate space indexed by `Fin m`. -/
abbrev Coord (m : ℕ) := EuclideanSpace ℝ (Fin m)

namespace Coord

/-- Regard a finite real-valued function as a Euclidean coordinate vector. -/
def ofFun {m : ℕ} (x : Fin m → ℝ) : Coord m :=
  WithLp.toLp 2 x

/-- Regard a Euclidean coordinate vector as a finite real-valued function. -/
def toFun {m : ℕ} (x : Coord m) : Fin m → ℝ :=
  WithLp.ofLp x

@[simp]
theorem ofFun_apply {m : ℕ} (x : Fin m → ℝ) (i : Fin m) : ofFun x i = x i :=
  rfl

@[simp]
theorem toFun_apply {m : ℕ} (x : Coord m) (i : Fin m) : toFun x i = x i :=
  rfl

@[simp]
theorem ofFun_toFun {m : ℕ} (x : Coord m) : ofFun (toFun x) = x :=
  WithLp.toLp_ofLp 2 x

@[simp]
theorem toFun_ofFun {m : ℕ} (x : Fin m → ℝ) : toFun (ofFun x) = x :=
  WithLp.ofLp_toLp 2 x

end Coord

/-- Apply a scalar function coordinatewise to a Euclidean vector. -/
def coordinateMap {m : ℕ} (f : ℝ → ℝ) (x : Coord m) : Coord m :=
  Coord.ofFun (fun i ↦ f (x i))

@[simp]
theorem coordinateMap_apply {m : ℕ} (f : ℝ → ℝ) (x : Coord m) (i : Fin m) :
    coordinateMap f x i = f (x i) :=
  rfl

/-- The Euclidean vector whose coordinates are all one. -/
def allOnesVector (m : ℕ) : Coord m :=
  Coord.ofFun (fun _ ↦ 1)

@[simp]
theorem allOnesVector_apply (m : ℕ) (i : Fin m) : allOnesVector m i = 1 :=
  rfl

/-- The set of vectors whose coordinates are all at most `c`. -/
def lowerOrthant {m : ℕ} (c : ℝ) : Set (Coord m) :=
  {x | ∀ i, x i ≤ c}

/-- An equal-threshold lower orthant is measurable. -/
theorem measurableSet_lowerOrthant {m : ℕ} (c : ℝ) :
    MeasurableSet (lowerOrthant (m := m) c) := by
  rw [lowerOrthant, Set.setOf_forall]
  refine MeasurableSet.iInter fun i ↦ measurableSet_le ?_ measurable_const
  simpa only [EuclideanSpace.coe_proj] using
    (EuclideanSpace.proj (𝕜 := ℝ) i).measurable

end WeakSimplex

end
end


-- ===== module Solutions.WSC.Core.Matrix =====
section

/-!
# Matrix action and quadratic forms

This module fixes the project's all-ones matrix, Euclidean matrix action, and real quadratic-form
representation.
-/

noncomputable section

open scoped InnerProductSpace

namespace WeakSimplex

/-- The square matrix whose entries are all one. -/
def allOnesMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  fun _ _ ↦ 1

@[simp]
theorem allOnesMatrix_apply (m : ℕ) (i j : Fin m) : allOnesMatrix m i j = 1 :=
  rfl

/-- Apply a square real matrix to a Euclidean coordinate vector. -/
def matrixMul {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) (x : Coord m) : Coord m :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) R x

@[simp]
theorem matrixMul_ofFun {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) (x : Fin m → ℝ) :
    matrixMul R (Coord.ofFun x) = Coord.ofFun (R.mulVec x) :=
  Matrix.toEuclideanCLM_toLp R x

/-- The quadratic form of a real matrix on Euclidean coordinate space. -/
def qform {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) (x : Coord m) : ℝ :=
  ⟪x, matrixMul R x⟫_ℝ

/-- Express the project quadratic form as a finite dot product. -/
theorem qform_eq_dotProduct {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) (x : Coord m) :
    qform R x = Coord.toFun x ⬝ᵥ R.mulVec (Coord.toFun x) := by
  simpa only [qform, matrixMul, Coord.toFun] using Matrix.inner_toEuclideanCLM R x x

end WeakSimplex

end
end


-- ===== module Solutions.WSC.Core.Correlation =====
section

/-!
# Correlation and admissible covariance predicates

This module records the transparent matrix predicates used at the analytic theorem boundary.
-/

namespace WeakSimplex

/-- A positive-semidefinite real matrix with unit diagonal. -/
def IsCorrelation {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  R.PosSemidef ∧ ∀ i, R i i = 1

/-- A correlation matrix satisfying the weak-simplex rank-one domination condition. -/
def IsWeakSimplexCov {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  IsCorrelation R ∧
    (R - (1 / (m : ℝ)) • allOnesMatrix m).PosSemidef

end WeakSimplex


end


-- ===== module Solutions.WSC.Gaussian.Regularization =====
section

/-!
# Gaussian covariance regularization

This module packages the covariance regularization and Gaussian coupling shared by singular-limit
arguments. It contains no orthant- or rigidity-specific result.
-/

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Topology

namespace WeakSimplex

/-- Couple a covariance with an independent standard Gaussian at weight `ε`. -/
def gaussianRegularizationMap {m : ℕ} (ε : ℝ) :
    Coord m × Coord m → Coord m :=
  fun p ↦ Real.sqrt (1 - ε) • p.1 + Real.sqrt ε • p.2

private def weightedSumCLM {m : ℕ} (a b : ℝ) :
    Coord m × Coord m →L[ℝ] Coord m :=
  a • ContinuousLinearMap.fst ℝ (Coord m) (Coord m) +
    b • ContinuousLinearMap.snd ℝ (Coord m) (Coord m)

@[simp]
private theorem weightedSumCLM_apply {m : ℕ} (a b : ℝ) (p : Coord m × Coord m) :
    weightedSumCLM a b p = a • p.1 + b • p.2 := by
  rfl

private theorem covariance_weightedCoords
    {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) (hR : R.PosSemidef)
    (a b : ℝ) (i j : Fin m) :
    cov[fun p : Coord m × Coord m ↦ a * p.1 i + b * p.2 i,
        fun p : Coord m × Coord m ↦ a * p.1 j + b * p.2 j;
        (multivariateGaussian (0 : Coord m) R).prod (stdGaussian (Coord m))] =
      a ^ 2 * R i j + b ^ 2 * if i = j then 1 else 0 := by
  let μ := multivariateGaussian (0 : Coord m) R
  let ν := stdGaussian (Coord m)
  have hRi : MemLp (fun x : Coord m ↦ x i) 2 μ := by
    simpa [μ] using IsGaussian.memLp_dual μ (EuclideanSpace.proj i) 2 (by simp)
  have hRj : MemLp (fun x : Coord m ↦ x j) 2 μ := by
    simpa [μ] using IsGaussian.memLp_dual μ (EuclideanSpace.proj j) 2 (by simp)
  have hZi : MemLp (fun x : Coord m ↦ x i) 2 ν := by
    simpa [ν] using IsGaussian.memLp_dual ν (EuclideanSpace.proj i) 2 (by simp)
  have hZj : MemLp (fun x : Coord m ↦ x j) 2 ν := by
    simpa [ν] using IsGaussian.memLp_dual ν (EuclideanSpace.proj j) 2 (by simp)
  have hRia : MemLp (fun p : Coord m × Coord m ↦ a * p.1 i) 2 (μ.prod ν) :=
    (hRi.comp_fst ν).const_mul a
  have hRja : MemLp (fun p : Coord m × Coord m ↦ a * p.1 j) 2 (μ.prod ν) :=
    (hRj.comp_fst ν).const_mul a
  have hZib : MemLp (fun p : Coord m × Coord m ↦ b * p.2 i) 2 (μ.prod ν) :=
    (hZi.comp_snd μ).const_mul b
  have hZjb : MemLp (fun p : Coord m × Coord m ↦ b * p.2 j) 2 (μ.prod ν) :=
    (hZj.comp_snd μ).const_mul b
  have hRR :
      cov[fun p : Coord m × Coord m ↦ p.1 i, fun p ↦ p.1 j; μ.prod ν] =
        cov[fun x : Coord m ↦ x i, fun x ↦ x j; μ] := by
    exact (measurePreserving_fst (μ := μ) (ν := ν)).hasLaw.covariance_fun_comp
      (f := fun x : Coord m ↦ x i) (g := fun x : Coord m ↦ x j)
      (Measurable.aemeasurable (by fun_prop)) (Measurable.aemeasurable (by fun_prop))
  have hZZ :
      cov[fun p : Coord m × Coord m ↦ p.2 i, fun p ↦ p.2 j; μ.prod ν] =
        cov[fun x : Coord m ↦ x i, fun x ↦ x j; ν] := by
    exact (measurePreserving_snd (μ := μ) (ν := ν)).hasLaw.covariance_fun_comp
      (f := fun x : Coord m ↦ x i) (g := fun x : Coord m ↦ x j)
      (Measurable.aemeasurable (by fun_prop)) (Measurable.aemeasurable (by fun_prop))
  have hRZ :
      cov[fun p : Coord m × Coord m ↦ p.1 i, fun p ↦ p.2 j; μ.prod ν] = 0 :=
    covariance_fst_snd_prod hRi hZj
  have hZR :
      cov[fun p : Coord m × Coord m ↦ p.2 i, fun p ↦ p.1 j; μ.prod ν] = 0 := by
    rw [covariance_comm]
    exact covariance_fst_snd_prod hRj hZi
  have hcovR : cov[fun x : Coord m ↦ x i, fun x ↦ x j; μ] = R i j := by
    exact covariance_eval_multivariateGaussian hR i j
  have hcovOne :
      cov[fun x : Coord m ↦ x i, fun x ↦ x j; ν] =
        if i = j then 1 else 0 := by
    change cov[fun x : Coord m ↦ x i, fun x ↦ x j; stdGaussian (Coord m)] = _
    rw [← multivariateGaussian_zero_one]
    rw [covariance_eval_multivariateGaussian Matrix.PosSemidef.one]
    exact Matrix.one_apply
  change cov[(fun p : Coord m × Coord m ↦ a * p.1 i) +
        (fun p ↦ b * p.2 i),
      (fun p ↦ a * p.1 j) + (fun p ↦ b * p.2 j); μ.prod ν] = _
  rw [covariance_add_left hRia hZib (hRja.add hZjb),
    covariance_add_right hRia hRja hZjb,
    covariance_add_right hZib hRja hZjb]
  simp only [covariance_const_mul_left, covariance_const_mul_right,
    hRR, hZZ, hRZ, hZR, hcovR, hcovOne]
  ring

private theorem map_weightedGaussianSum
    {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) (hR : R.PosSemidef) (a b : ℝ) :
    Measure.map (fun p : Coord m × Coord m ↦ a • p.1 + b • p.2)
        ((multivariateGaussian (0 : Coord m) R).prod (stdGaussian (Coord m))) =
      multivariateGaussian (0 : Coord m)
        (a ^ 2 • R + b ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ)) := by
  have hS :
      (a ^ 2 • R + b ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef :=
    (hR.smul (sq_nonneg a)).add (Matrix.PosSemidef.one.smul (sq_nonneg b))
  change Measure.map (weightedSumCLM a b)
      ((multivariateGaussian (0 : Coord m) R).prod (stdGaussian (Coord m))) = _
  apply IsGaussian.ext
  · simp only [id_eq, integral_id_multivariateGaussian]
    rw [ContinuousLinearMap.integral_id_map]
    · have hInt :
          Integrable (fun x : Coord m × Coord m ↦ x)
            ((multivariateGaussian (0 : Coord m) R).prod (stdGaussian (Coord m))) := by
        exact IsGaussian.integrable_fun_id
      rw [← (weightedSumCLM a b).integral_comp_comm hInt]
      rw [integral_continuousLinearMap_prod]
      · simp only [ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
          weightedSumCLM_apply, smul_zero, zero_add, add_zero]
        rw [integral_smul, integral_smul, integral_id_multivariateGaussian,
          integral_id_stdGaussian]
        simp
      · exact IsGaussian.integrable_fun_id
      · exact IsGaussian.integrable_fun_id
    · exact IsGaussian.integrable_id
  rw [← ContinuousLinearMap.toBilinForm_inj]
  refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
    fun i j ↦ ?_
  rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
    covarianceBilin_apply_eq_cov, covariance_map]
  · have hi :
        (fun u ↦ inner ℝ ((EuclideanSpace.basisFun (Fin m) ℝ).toBasis i) u) ∘
            weightedSumCLM a b =
          fun p : Coord m × Coord m ↦ a * p.1 i + b * p.2 i := by
      ext p
      simp [PiLp.inner_apply]
    have hj :
        (fun u ↦ inner ℝ ((EuclideanSpace.basisFun (Fin m) ℝ).toBasis j) u) ∘
            weightedSumCLM a b =
          fun p : Coord m × Coord m ↦ a * p.1 j + b * p.2 j := by
      ext p
      simp [PiLp.inner_apply]
    rw [hi, hj, covariance_weightedCoords R hR a b i j,
      covarianceBilin_multivariateGaussian hS]
    simp [Matrix.one_apply]
  any_goals exact Measurable.aestronglyMeasurable (by fun_prop)
  · fun_prop
  · exact IsGaussian.memLp_two_id

/-- The Gaussian regularization coupling has the convexly regularized covariance. -/
theorem map_gaussianRegularization_eq_multivariateGaussian
    {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) (hR : R.PosSemidef)
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    Measure.map (gaussianRegularizationMap ε)
        ((multivariateGaussian (0 : Coord m) R).prod (stdGaussian (Coord m))) =
      multivariateGaussian (0 : Coord m) ((1 - ε) • R + ε • 1) := by
  change Measure.map
      (fun p : Coord m × Coord m ↦
        Real.sqrt (1 - ε) • p.1 + Real.sqrt ε • p.2) _ = _
  simpa only [Real.sq_sqrt (sub_nonneg.mpr hε₁),
    Real.sq_sqrt hε₀] using
    map_weightedGaussianSum R hR (Real.sqrt (1 - ε)) (Real.sqrt ε)

/-- The dyadic positive regularization sequence used by covariance limits. -/
def regularizationEpsilon (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (n + 1)

/-- Every dyadic regularization parameter is positive. -/
theorem regularizationEpsilon_pos (n : ℕ) :
    0 < regularizationEpsilon n := by
  simp only [regularizationEpsilon]
  positivity

/-- Every dyadic regularization parameter is strictly below one. -/
theorem regularizationEpsilon_lt_one (n : ℕ) :
    regularizationEpsilon n < 1 := by
  exact pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero n)

/-- The dyadic regularization parameters tend to zero. -/
theorem tendsto_regularizationEpsilon :
    Tendsto regularizationEpsilon atTop (nhds 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    (show ‖(1 / 2 : ℝ)‖ < 1 by norm_num)
  change Tendsto ((fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) ∘ fun n ↦ n + 1) atTop (nhds 0)
  exact h.comp (tendsto_add_atTop_nat 1)

/-- The coupled regularized vector converges pointwise to its first component. -/
theorem tendsto_gaussianRegularizationMap
    {m : ℕ} (p : Coord m × Coord m) :
    Tendsto (fun n ↦ gaussianRegularizationMap (regularizationEpsilon n) p)
      atTop (nhds p.1) := by
  have hsqrtOne :
      Tendsto (fun n ↦ Real.sqrt (1 - regularizationEpsilon n)) atTop (nhds 1) := by
    have hone : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
    simpa using (hone.sub tendsto_regularizationEpsilon).sqrt
  have hsqrtZero :
      Tendsto (fun n ↦ Real.sqrt (regularizationEpsilon n)) atTop (nhds 0) := by
    simpa using tendsto_regularizationEpsilon.sqrt
  simpa [gaussianRegularizationMap] using
    (hsqrtOne.smul_const p.1).add (hsqrtZero.smul_const p.2)

/-- Dyadically regularized Gaussian laws converge in distribution to the original law. -/
theorem tendstoInDistribution_regularized_multivariateGaussian
    {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) (hR : R.PosSemidef) :
    TendstoInDistribution (fun _ : ℕ ↦ id) atTop id
      (fun n ↦ multivariateGaussian (0 : Coord m)
        ((1 - (1 / 2 : ℝ) ^ (n + 1)) • R + (1 / 2 : ℝ) ^ (n + 1) • 1))
      (multivariateGaussian (0 : Coord m) R) := by
  let P := (multivariateGaussian (0 : Coord m) R).prod (stdGaussian (Coord m))
  have hcouple : TendstoInDistribution
      (fun n ↦ gaussianRegularizationMap (regularizationEpsilon n)) atTop Prod.fst
      (fun _ ↦ P) P := by
    apply tendstoInDistribution_of_ae_tendsto
    · exact fun n ↦
        (weightedSumCLM (Real.sqrt (1 - regularizationEpsilon n))
          (Real.sqrt (regularizationEpsilon n))).measurable.aemeasurable
    · exact measurable_fst.aemeasurable
    · exact Filter.Eventually.of_forall tendsto_gaussianRegularizationMap
  have hlaw (n : ℕ) :
      P.map (gaussianRegularizationMap (regularizationEpsilon n)) =
        multivariateGaussian (0 : Coord m)
          ((1 - regularizationEpsilon n) • R + regularizationEpsilon n • 1) := by
    dsimp only [P]
    exact map_gaussianRegularization_eq_multivariateGaussian R hR _
      (regularizationEpsilon_pos n).le (regularizationEpsilon_lt_one n).le
  have hfstLaw : P.map Prod.fst = multivariateGaussian (0 : Coord m) R := by
    dsimp only [P]
    exact measurePreserving_fst.map_eq
  refine ⟨fun _ ↦ measurable_id.aemeasurable, measurable_id.aemeasurable, ?_⟩
  have ht := hcouple.tendsto
  simp only [hlaw, hfstLaw] at ht
  simpa only [Measure.map_id, regularizationEpsilon] using ht

private theorem centeredIdentity_posSemidef {m : ℕ} (hm : 0 < m) :
    ((1 : Matrix (Fin m) (Fin m) ℝ) -
      (1 / (m : ℝ)) • allOnesMatrix m).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · refine Matrix.IsHermitian.sub Matrix.isHermitian_one ?_
    apply Matrix.IsHermitian.smul
    · ext i j
      simp [allOnesMatrix]
    · simp
  · intro x
    have hrewrite :
        star x ⬝ᵥ (((1 : Matrix (Fin m) (Fin m) ℝ) -
          (1 / (m : ℝ)) • allOnesMatrix m).mulVec x) =
          (∑ i, x i ^ 2) - (1 / (m : ℝ)) * (∑ i, x i) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.one_apply,
        Matrix.smul_apply, smul_eq_mul, allOnesMatrix_apply]
      calc
        (∑ i, x i * ∑ j,
          ((if i = j then 1 else 0) - (1 / (m : ℝ)) * 1) * x j) =
            ∑ i, x i * (x i - (1 / (m : ℝ)) * ∑ j, x j) := by
              apply Finset.sum_congr rfl
              intro i _
              congr 1
              simp_rw [sub_mul]
              rw [Finset.sum_sub_distrib]
              simp only [mul_one]
              rw [show (∑ j, (if i = j then 1 else 0) * x j) = x i by simp]
              rw [← Finset.mul_sum]
        _ = (∑ i, x i ^ 2) - (1 / (m : ℝ)) * (∑ i, x i) ^ 2 := by
              simp_rw [mul_sub]
              rw [Finset.sum_sub_distrib]
              congr 1
              · simp only [pow_two]
              · rw [← Finset.sum_mul]
                ring
    rw [hrewrite]
    have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
    have hcs : (∑ i, x i) ^ 2 ≤ (m : ℝ) * ∑ i, x i ^ 2 := by
      simpa using
        (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := x))
    have hdiv : (∑ i, x i) ^ 2 / (m : ℝ) ≤ ∑ i, x i ^ 2 :=
      (div_le_iff₀ hmR).2 (by simpa [mul_comm] using hcs)
    rw [sub_nonneg]
    simpa [div_eq_inv_mul, mul_comm] using hdiv

/-- Convexly regularize a covariance matrix toward the identity. -/
def regularizedCovariance {m : ℕ}
    (R : Matrix (Fin m) (Fin m) ℝ) (ε : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  (1 - ε) • R + ε • 1

/-- Positive regularization of a positive-semidefinite matrix is positive-definite. -/
theorem regularizedCovariance_posDef
    {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) (hR : R.PosSemidef)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (regularizedCovariance R ε).PosDef := by
  have hleft : ((1 - ε) • R).PosSemidef := hR.smul (by linarith)
  have hright : (ε • (1 : Matrix (Fin m) (Fin m) ℝ)).PosDef :=
    Matrix.PosDef.one.smul hε0
  exact Matrix.PosDef.posSemidef_add hleft hright

/-- Regularization preserves the correlation-matrix predicate. -/
theorem regularizedCovariance_isCorrelation
    {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ)
    (hR : IsCorrelation R) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    IsCorrelation (regularizedCovariance R ε) := by
  have hpd := regularizedCovariance_posDef R hR.1 hε0 hε1
  refine ⟨hpd.posSemidef, ?_⟩
  intro i
  simp [regularizedCovariance, hR.2 i]

/-- Regularization preserves the weak-simplex covariance predicate. -/
theorem regularizedCovariance_isWeakSimplexCov
    {m : ℕ} (hm : 0 < m) (R : Matrix (Fin m) (Fin m) ℝ)
    (hR : IsWeakSimplexCov R) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    IsWeakSimplexCov (regularizedCovariance R ε) := by
  refine ⟨regularizedCovariance_isCorrelation R hR.1 hε0 hε1, ?_⟩
  have hrewrite :
        regularizedCovariance R ε - (1 / (m : ℝ)) • allOnesMatrix m =
          (1 - ε) • (R - (1 / (m : ℝ)) • allOnesMatrix m) +
            ε • ((1 : Matrix (Fin m) (Fin m) ℝ) -
              (1 / (m : ℝ)) • allOnesMatrix m) := by
        ext i j
        simp [regularizedCovariance]
        ring
  rw [hrewrite]
  exact (hR.2.smul (by linarith)).add
    ((centeredIdentity_posSemidef hm).smul hε0.le)

end WeakSimplex

end
end


-- ===== module Solutions.WSC.Vendor.StatLean.PiWithDensity =====
section

/-!
Vendored from StatLean commit `31c61ed887bf3be0def314a3b3e5375d203b5ba1`, original path
`StatLean/AsymptoticStatistics/ForMathlib/PiWithDensity.lean` (Apache-2.0).

Changes are limited to this attribution block and outer `WeakSimplex.Vendor.StatLean`
namespace isolation. The declaration bodies match the selected upstream source.
-/

namespace WeakSimplex.Vendor.StatLean

/-!
# Pi measure under withDensity

A pi-measure tilted by a product density decomposes componentwise into the product
of individually-tilted measures:
```
(Measure.pi μ).withDensity (fun x => ∏ i, f i (x i))
  = Measure.pi (fun i => (μ i).withDensity (f i))
```

Middle brick in the multivariate Girsanov chain used by Theorem 7.10 `hTilt`: given
the 1D Girsanov identity `(gaussianReal 0 1).withDensity (exp-shift) = gaussianReal a 1`
and `map_pi_eq_stdGaussian`, this theorem promotes it from 1D to finite products.

The proof goes through an ENNReal version of
`MeasureTheory.integral_fintype_prod_eq_prod`, which Mathlib (at `v4.29.1`) only has
for the Bochner integral. We derive the ENNReal analogue by induction on `Fin n`
using `measurePreserving_piFinSuccAbove` + `lintegral_prod_mul`, then lift to a
general `Fintype` via `measurePreserving_piCongrLeft`, and finally apply
`Measure.pi_eq` on rectangles.
-/

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory

section LintegralProd

variable {ι : Type*} [Fintype ι]

set_option backward.isDefEq.respectTransparency false in
/-- **ENNReal Fubini on `Fin n`**: the `lintegral` of a product of per-coordinate
functions over `Measure.pi μ` factors as a product of per-coordinate lintegrals.

ENNReal analogue of `MeasureTheory.integral_fin_nat_prod_eq_prod`. Proved by induction
on `n` using `measurePreserving_piFinSuccAbove` + `lintegral_prod_mul`. -/
theorem lintegral_fin_nat_prod_eq_prod {n : ℕ} {E : Fin n → Type*}
    {mE : ∀ i, MeasurableSpace (E i)} {μ : (i : Fin n) → Measure (E i)}
    [∀ i, SigmaFinite (μ i)] {f : (i : Fin n) → E i → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : (i : Fin n) → E i, ∏ i, f i (x i) ∂Measure.pi μ
      = ∏ i, ∫⁻ x, f i x ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
      have mp := measurePreserving_piFinSuccAbove μ 0
      have h_prod_meas : Measurable fun x : (i : Fin (n + 1)) → E i => ∏ i, f i (x i) :=
        Finset.measurable_prod _ (fun i _ => (hf i).comp (measurable_pi_apply i))
      have hf0_ae : AEMeasurable (f 0) (μ 0) := (hf 0).aemeasurable
      have h_tail_ae :
          AEMeasurable (fun y : (i : Fin n) → E i.succ => ∏ i, f i.succ (y i))
            (Measure.pi (fun i => μ i.succ)) :=
        (Finset.measurable_prod _ (fun i _ =>
          (hf _).comp (measurable_pi_apply i))).aemeasurable
      have ih' : ∫⁻ y : (i : Fin n) → E i.succ, ∏ i, f i.succ (y i)
                   ∂Measure.pi (fun i : Fin n => μ i.succ)
                 = ∏ i : Fin n, ∫⁻ x, f i.succ x ∂μ i.succ :=
        ih (E := fun i : Fin n => E i.succ) (μ := fun i : Fin n => μ i.succ)
           (f := fun i : Fin n => f i.succ) (fun i => hf _)
      calc ∫⁻ x : (i : Fin (n + 1)) → E i, ∏ i, f i (x i) ∂Measure.pi μ
          = ∫⁻ z : E 0 × ((i : Fin n) → E i.succ),
              f 0 z.1 * ∏ i, f i.succ (z.2 i)
              ∂((μ 0).prod (Measure.pi (fun i => μ i.succ))) := by
            rw [← mp.symm.lintegral_comp h_prod_meas]
            simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
              Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
              Fin.zero_succAbove, cast_eq, Fin.cons_zero]
        _ = (∫⁻ x, f 0 x ∂μ 0)
              * ∫⁻ y : (i : Fin n) → E i.succ,
                  (∏ i : Fin n, f i.succ (y i)) ∂Measure.pi (fun i : Fin n => μ i.succ) :=
            lintegral_prod_mul hf0_ae h_tail_ae
        _ = (∫⁻ x, f 0 x ∂μ 0) * ∏ i : Fin n, ∫⁻ x, f i.succ x ∂μ i.succ := by rw [ih']
        _ = ∏ i, ∫⁻ x, f i x ∂μ i := by
            rw [← Fin.prod_univ_succ (fun i : Fin (n + 1) => ∫⁻ x, f i x ∂μ i)]

/-- **ENNReal Fubini on a general `Fintype`**: same factorisation as
`lintegral_fin_nat_prod_eq_prod`, but with variables indexed by any finite type.
Lifts the `Fin n` case through `measurePreserving_piCongrLeft`. -/
theorem lintegral_fintype_prod_eq_prod {E : ι → Type*}
    {mE : ∀ i, MeasurableSpace (E i)} {μ : (i : ι) → Measure (E i)}
    [∀ i, SigmaFinite (μ i)] {f : (i : ι) → E i → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : (i : ι) → E i, ∏ i, f i (x i) ∂Measure.pi μ
      = ∏ i, ∫⁻ x, f i x ∂μ i := by
  let e := (Fintype.equivFin ι).symm
  have mp := measurePreserving_piCongrLeft (fun i => μ i) e
  have h_meas : Measurable fun x : (i : ι) → E i => ∏ i, f i (x i) :=
    Finset.measurable_prod _ (fun i _ => (hf i).comp (measurable_pi_apply i))
  rw [← mp.lintegral_comp h_meas]
  simp_rw [← e.prod_comp, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply_apply]
  exact lintegral_fin_nat_prod_eq_prod (fun i => hf _)

end LintegralProd

section PiWithDensity

variable {ι : Type*} [Fintype ι]

/-- **Pi measure tilted by a product density**. A product of per-coordinate densities
applied to the product measure equals the product of per-coordinate tilted measures:
```
(Measure.pi μ).withDensity (fun x => ∏ i, f i (x i))
  = Measure.pi (fun i => (μ i).withDensity (f i))
```

Proof: compare both sides on rectangles using `Measure.pi_eq`. On a rectangle
`Set.univ.pi s`, the left side becomes `∫⁻ x in pi s, ∏ f i (x i) ∂pi μ`, and the
rectangle indicator factors as a product of indicators; `lintegral_fintype_prod_eq_prod`
then splits the integral into `∏ i, ∫⁻ (s i).indicator (f i)`, each of which is
`(μ i).withDensity (f i) (s i)` by `withDensity_apply`.

Second step of the multivariate Girsanov chain (Theorem 7.10 `hTilt`); combines with
`gaussianReal_withDensity_exp_shift` and `map_pi_eq_stdGaussian` to give the standard
multivariate Gaussian Girsanov identity on `EuclideanSpace ℝ (Fin k)`. -/
theorem pi_withDensity_prod {E : ι → Type*}
    {mE : ∀ i, MeasurableSpace (E i)} {μ : (i : ι) → Measure (E i)}
    [∀ i, SigmaFinite (μ i)] {f : (i : ι) → E i → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i))
    [∀ i, SigmaFinite ((μ i).withDensity (f i))] :
    (Measure.pi μ).withDensity (fun x => ∏ i, f i (x i))
      = Measure.pi (fun i => (μ i).withDensity (f i)) := by
  classical
  refine (Measure.pi_eq (μ := fun i => (μ i).withDensity (f i)) fun s hs => ?_).symm
  -- LHS on the rectangle `∏ᵢ sᵢ`.
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  -- Rewrite indicator of a rectangle as a product of indicators.
  have h_indic : ∀ x : (i : ι) → E i,
      (Set.univ.pi s).indicator (fun x => ∏ i, f i (x i)) x
        = ∏ i, (s i).indicator (f i) (x i) := by
    intro x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [Set.indicator_of_mem (hx i (Set.mem_univ _))]
    · rw [Set.indicator_of_notMem hx]
      rw [Set.mem_univ_pi] at hx
      push Not at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i)
        (Set.indicator_of_notMem hi _)).symm
  simp_rw [h_indic]
  -- Apply the ENNReal Fubini factorisation.
  rw [lintegral_fintype_prod_eq_prod (fun i => (hf i).indicator (hs i))]
  -- Reassemble each factor as `(μ i).withDensity (f i) (s i)`.
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [lintegral_indicator (hs i), ← withDensity_apply _ (hs i)]

end PiWithDensity

end MeasureTheory

end WeakSimplex.Vendor.StatLean


end


-- ===== module Solutions.WSC.Vendor.StatLean.PiGaussian =====
section

/-!
Vendored from StatLean commit `31c61ed887bf3be0def314a3b3e5375d203b5ba1`, original path
`StatLean/AsymptoticStatistics/ForMathlib/PiGaussian.lean` (Apache-2.0).

Changes are limited to this attribution block, the local `PiWithDensity` import, and outer
`WeakSimplex.Vendor.StatLean` namespace isolation. The declaration bodies match upstream.
-/

/-!
# Pi-product of standard 1D Gaussians

Two basic facts about `Measure.pi (fun _ => gaussianReal 0 1)` on `ι → ℝ`:

* `pi_gaussianReal_eq_withDensity` — the Pi-product Gaussian equals the Lebesgue
  measure on `ι → ℝ` tilted by the product density `∏ i, gaussianPDF 0 1 (x i)`.
* `pi_gaussianReal_neg_invariant` — Pi-product Gaussian is preserved by `x ↦ -x`.

Used by `Anderson.lean` (PL application + symmetry) and
`MultivariateGaussianWeakLimit.lean` (AC chain for `multivariateGaussian 0 S`
when `S.PosDef`).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace WeakSimplex.Vendor.StatLean
namespace AsymptoticStatistics

variable {ι : Type*} [Fintype ι]

/-- **`Measure.pi (gaussianReal 0 1) = volume.withDensity ρ`** where
`ρ x = ∏ i, gaussianPDF 0 1 (x i)` is the standard Pi Gaussian density on `ι → ℝ`.

Bridges Pi standard Gaussian to a Lebesgue density form. Closed via
`pi_withDensity_prod`. -/
lemma pi_gaussianReal_eq_withDensity :
    Measure.pi (fun _ : ι => gaussianReal 0 1)
      = (volume : Measure (ι → ℝ)).withDensity
          (fun x => ∏ i, gaussianPDF 0 1 (x i)) := by
  have h_each : (fun _ : ι => gaussianReal 0 1)
      = fun _ : ι => (volume : Measure ℝ).withDensity (gaussianPDF 0 1) := by
    funext _
    exact gaussianReal_of_var_ne_zero 0 one_ne_zero
  -- Provide the `SigmaFinite` instance for the tilted measure (it equals
  -- `gaussianReal 0 1`, a probability measure).
  haveI : SigmaFinite ((volume : Measure ℝ).withDensity (gaussianPDF 0 1)) := by
    rw [← gaussianReal_of_var_ne_zero 0 one_ne_zero]
    infer_instance
  rw [h_each, ← MeasureTheory.pi_withDensity_prod
    (fun _ : ι => measurable_gaussianPDF 0 1)]
  rfl

/-- **Pi standard Gaussian is invariant under negation** `x ↦ -x`.

Each component `gaussianReal 0 1` is symmetric (`gaussianReal_map_neg` with mean 0);
the Pi product preserves this via `MeasureTheory.measurePreserving_pi`. -/
lemma pi_gaussianReal_neg_invariant :
    Measure.map (fun x : ι → ℝ => -x) (Measure.pi (fun _ : ι => gaussianReal 0 1))
      = Measure.pi (fun _ : ι => gaussianReal 0 1) := by
  have h_each : ∀ _ : ι, MeasurePreserving (fun x : ℝ => -x) (gaussianReal 0 1)
      (gaussianReal 0 1) := by
    intro _
    refine ⟨measurable_neg, ?_⟩
    have := gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1)
    rwa [neg_zero] at this
  exact (MeasureTheory.measurePreserving_pi _ _ h_each).map_eq

end AsymptoticStatistics
end WeakSimplex.Vendor.StatLean


end


-- ===== module Solutions.WSC.Vendor.StatLean.WithDensityMap =====
section

/-!
Vendored from StatLean commit `31c61ed887bf3be0def314a3b3e5375d203b5ba1`, original path
`StatLean/AsymptoticStatistics/ForMathlib/Contiguity.lean`, lines 197--213
(Apache-2.0).

Changes are limited to direct imports, this attribution block, and outer
`WeakSimplex.Vendor.StatLean` namespace isolation. The declaration body matches the
selected upstream slice.
-/

namespace WeakSimplex.Vendor.StatLean

open scoped ENNReal

namespace AsymptoticStatistics

/-- **Commuting `withDensity` past `Measure.map`**:
`(μ.map φ).withDensity h = (μ.withDensity (h ∘ φ)).map φ`, for measurable `φ` and `h`.

Useful for pushing a density through a measurable pushforward — e.g., when a joint
law `π_tilted = π.map φ` is `withDensity`-ed against a function `h` that factors
through `φ`, the calculation can be pulled back to `π` under the composed density. -/
lemma Measure.withDensity_map_eq_map_withDensity
    {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
    (μ : MeasureTheory.Measure α) (φ : α → β) (hφ : Measurable φ)
    (h : β → ℝ≥0∞) (hh : Measurable h) :
    (μ.map φ).withDensity h = (μ.withDensity (h ∘ φ)).map φ := by
  refine MeasureTheory.Measure.ext (fun A hA => ?_)
  rw [MeasureTheory.withDensity_apply _ hA,
      MeasureTheory.Measure.map_apply hφ hA,
      MeasureTheory.withDensity_apply _ (hφ hA),
      MeasureTheory.setLIntegral_map hA hh hφ]
  rfl

end AsymptoticStatistics

end WeakSimplex.Vendor.StatLean


end


-- ===== module Solutions.WSC.Gaussian.DensityRatio =====
section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProduct InnerProductSpace MatrixOrder

namespace WeakSimplex

variable {ι : Type*} [Fintype ι]

private def stdDensity (x : EuclideanSpace ℝ ι) : ℝ≥0∞ :=
  ∏ i, gaussianPDF 0 1 (x i)

private lemma measurable_stdDensity : Measurable (stdDensity (ι := ι)) := by
  unfold stdDensity
  fun_prop

private lemma stdDensity_ne_zero (x : EuclideanSpace ℝ ι) : stdDensity x ≠ 0 := by
  unfold stdDensity
  rw [Finset.prod_ne_zero_iff]
  intro i _
  exact (gaussianPDF_pos 0 one_ne_zero (x i)).ne'

private lemma stdDensity_ne_top (x : EuclideanSpace ℝ ι) : stdDensity x ≠ ∞ := by
  exact ENNReal.prod_ne_top fun _ _ ↦ gaussianPDF_ne_top

private lemma toReal_stdDensity (x : EuclideanSpace ℝ ι) :
    (stdDensity x).toReal =
      (Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι *
        Real.exp (-‖x‖ ^ 2 / 2) := by
  rw [stdDensity, ENNReal.toReal_prod]
  simp_rw [toReal_gaussianPDF, gaussianPDFReal]
  rw [Finset.prod_mul_distrib]
  simp_rw [← Real.exp_sum]
  rw [EuclideanSpace.real_norm_sq_eq]
  have hsqrt : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  simp only [NNReal.coe_one, mul_one, Nat.ofNat_nonneg, Real.sqrt_mul, mul_inv_rev,
    Finset.prod_const, Finset.card_univ, sub_zero, mul_eq_mul_left_iff, Real.exp_eq_exp,
    pow_eq_zero_iff', mul_eq_zero, inv_eq_zero, Real.sqrt_eq_zero, OfNat.ofNat_ne_zero,
    or_false, ne_eq, hsqrt, false_and]
  rw [← Finset.sum_div, Finset.sum_neg_distrib]

private lemma stdDensity_div_eq_exp_norm (x y : EuclideanSpace ℝ ι) :
    stdDensity y / stdDensity x =
      ENNReal.ofReal (Real.exp (-(‖y‖ ^ 2 - ‖x‖ ^ 2) / 2)) := by
  rw [← ENNReal.toReal_eq_toReal_iff'
    (ENNReal.div_ne_top (stdDensity_ne_top y) (stdDensity_ne_zero x))
    ENNReal.ofReal_ne_top]
  rw [ENNReal.toReal_div, toReal_stdDensity, toReal_stdDensity,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hc : (Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι ≠ 0 := by
    apply pow_ne_zero
    exact inv_ne_zero (Real.sqrt_pos.2 (mul_pos zero_lt_two Real.pi_pos)).ne'
  field_simp [hc, Real.exp_ne_zero]
  rw [← Real.exp_add]
  congr 1
  ring

private lemma stdGaussian_eq_volume_withDensity :
    stdGaussian (EuclideanSpace ℝ ι) =
      (volume : Measure (EuclideanSpace ℝ ι)).withDensity stdDensity := by
  rw [← map_pi_eq_stdGaussian, Vendor.StatLean.AsymptoticStatistics.pi_gaussianReal_eq_withDensity]
  have hmap := Vendor.StatLean.AsymptoticStatistics.Measure.withDensity_map_eq_map_withDensity
    (volume : Measure (ι → ℝ)) (WithLp.toLp 2) (by fun_prop)
    (stdDensity (ι := ι)) measurable_stdDensity
  rw [(PiLp.volume_preserving_toLp ι).map_eq] at hmap
  exact hmap.symm.trans (by rfl)

variable [DecidableEq ι]

private lemma map_toEuclideanCLM_volume_eq_smul
    {M : Matrix ι ι ℝ} (hM : M.det ≠ 0) :
    Measure.map (Matrix.toEuclideanCLM (𝕜 := ℝ) M)
        (volume : Measure (EuclideanSpace ℝ ι)) =
      ENNReal.ofReal (|M.det|⁻¹) • volume := by
  rw [← (PiLp.volume_preserving_toLp ι).map_eq]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp :
      Matrix.toEuclideanCLM (𝕜 := ℝ) M ∘ WithLp.toLp 2 =
        WithLp.toLp 2 ∘ Matrix.toLin' M := by
    funext x
    simp [Function.comp_apply]
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop)]
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hM, Measure.map_smul,
    (PiLp.volume_preserving_toLp ι).map_eq]
  rw [abs_inv]

private def sqrtInvDensity (R : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : ℝ≥0∞ :=
  stdDensity ((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt R)⁻¹) x)

private def jacobianFactor (R : Matrix ι ι ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (|(CFC.sqrt R).det|⁻¹)

private def rawDensityRatio (R : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : ℝ≥0∞ :=
  jacobianFactor R * sqrtInvDensity R x / stdDensity x

private def explicitDensityRatio (R : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : ℝ≥0∞ :=
  ENNReal.ofReal ((Real.sqrt R.det)⁻¹ *
    Real.exp (-(x.ofLp ⬝ᵥ (R⁻¹ - 1).mulVec x.ofLp) / 2))

private lemma measurable_sqrtInvDensity (R : Matrix ι ι ℝ) :
    Measurable (sqrtInvDensity R) := by
  exact measurable_stdDensity.comp
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt R)⁻¹).continuous.measurable

private lemma measurable_rawDensityRatio (R : Matrix ι ι ℝ) :
    Measurable (rawDensityRatio R) := by
  exact (measurable_const.mul (measurable_sqrtInvDensity R)).div measurable_stdDensity

private lemma det_sqrt_ne_zero {R : Matrix ι ι ℝ} (hR : R.PosDef) :
    (CFC.sqrt R).det ≠ 0 := by
  rw [hR.posSemidef.det_sqrt]
  simpa using (Real.sqrt_pos.2 hR.det_pos).ne'

private lemma jacobianFactor_eq_det {R : Matrix ι ι ℝ} (hR : R.PosDef) :
    jacobianFactor R = ENNReal.ofReal (Real.sqrt R.det)⁻¹ := by
  rw [jacobianFactor, hR.posSemidef.det_sqrt]
  simp [abs_of_pos (Real.sqrt_pos.2 hR.det_pos)]

/-- The square-root transport has the intended inverse-covariance quadratic form. -/
private lemma norm_sqrt_inv_sq_eq_qform {R : Matrix ι ι ℝ} (hR : R.PosDef)
    (x : EuclideanSpace ℝ ι) :
    ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt R)⁻¹) x‖ ^ 2 =
      x.ofLp ⬝ᵥ R⁻¹.mulVec x.ofLp := by
  let B : Matrix ι ι ℝ := CFC.sqrt R
  let A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) B⁻¹
  have hBself : IsSelfAdjoint B := by
    exact (CFC.sqrt_nonneg R).isSelfAdjoint
  have hBinvself : IsSelfAdjoint B⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse]
    exact hBself.ringInverse
  have hAself : IsSelfAdjoint A := by
    rw [isSelfAdjoint_iff, ← map_star, hBinvself.star_eq]
  have hAadj : A† = A := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact hAself.star_eq
  have hsqrt : B * B = R := by
    change (CFC.sqrt R) * (CFC.sqrt R) = R
    simpa [pow_two] using (CFC.sq_sqrt R)
  have hAA : A† ∘L A = Matrix.toEuclideanCLM (𝕜 := ℝ) R⁻¹ := by
    rw [hAadj]
    change A * A = _
    change Matrix.toEuclideanCLM (𝕜 := ℝ) B⁻¹ *
        Matrix.toEuclideanCLM (𝕜 := ℝ) B⁻¹ = _
    rw [← map_mul, ← Matrix.mul_inv_rev, hsqrt]
  change ‖A x‖ ^ 2 = _
  rw [A.apply_norm_sq_eq_inner_adjoint_right x, hAA]
  exact Matrix.inner_toEuclideanCLM R⁻¹ x x

private lemma qform_inv_sub_one {R : Matrix ι ι ℝ} (x : EuclideanSpace ℝ ι) :
    x.ofLp ⬝ᵥ (R⁻¹ - 1).mulVec x.ofLp =
      x.ofLp ⬝ᵥ R⁻¹.mulVec x.ofLp - ‖x‖ ^ 2 := by
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec,
    EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, pow_two]

private lemma rawDensityRatio_eq_explicit {R : Matrix ι ι ℝ} (hR : R.PosDef)
    (x : EuclideanSpace ℝ ι) :
    rawDensityRatio R x = explicitDensityRatio R x := by
  rw [rawDensityRatio, mul_div_assoc, jacobianFactor_eq_det hR,
    sqrtInvDensity, stdDensity_div_eq_exp_norm, norm_sqrt_inv_sq_eq_qform hR,
    ← qform_inv_sub_one (R := R) x, explicitDensityRatio]
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg R.det))]

private lemma multivariateGaussian_eq_smul_volume_withDensity
    {R : Matrix ι ι ℝ} (hR : R.PosDef) :
    multivariateGaussian 0 R =
      jacobianFactor R •
        (volume : Measure (EuclideanSpace ℝ ι)).withDensity (sqrtInvDensity R) := by
  let B : Matrix ι ι ℝ := CFC.sqrt R
  let A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) B
  have hBdet : B.det ≠ 0 := by
    simpa [B] using det_sqrt_ne_zero hR
  have hBunit : IsUnit B.det := isUnit_iff_ne_zero.mpr hBdet
  have hBA (x : EuclideanSpace ℝ ι) :
      (Matrix.toEuclideanCLM (𝕜 := ℝ) B⁻¹) (A x) = x := by
    change (Matrix.toEuclideanCLM (𝕜 := ℝ) B⁻¹)
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) B) x) = x
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
      Matrix.nonsing_inv_mul B hBunit, map_one]
    rfl
  have hcomp :
      sqrtInvDensity R ∘ A = stdDensity := by
    funext x
    simp [sqrtInvDensity, Function.comp_apply, A, B, hBA]
  have hmap := Vendor.StatLean.AsymptoticStatistics.Measure.withDensity_map_eq_map_withDensity
    (volume : Measure (EuclideanSpace ℝ ι)) A A.continuous.measurable
    (sqrtInvDensity R) (measurable_sqrtInvDensity R)
  have htransport :
      Measure.map A
          ((volume : Measure (EuclideanSpace ℝ ι)).withDensity stdDensity) =
        (Measure.map A volume).withDensity (sqrtInvDensity R) := by
    simpa [hcomp] using hmap.symm
  rw [multivariateGaussian, stdGaussian_eq_volume_withDensity]
  simp only [zero_add]
  change Measure.map A
      ((volume : Measure (EuclideanSpace ℝ ι)).withDensity stdDensity) = _
  rw [htransport, map_toEuclideanCLM_volume_eq_smul hBdet,
    MeasureTheory.withDensity_smul_measure]
  rfl

private theorem multivariateGaussian_eq_stdGaussian_withDensity_raw
    {R : Matrix ι ι ℝ} (hR : R.PosDef) :
    (stdGaussian (EuclideanSpace ℝ ι)).withDensity (rawDensityRatio R) =
      multivariateGaussian 0 R := by
  rw [stdGaussian_eq_volume_withDensity,
    ← MeasureTheory.withDensity_mul (volume : Measure (EuclideanSpace ℝ ι))
      measurable_stdDensity (measurable_rawDensityRatio R)]
  have hdensity :
      stdDensity * rawDensityRatio R = jacobianFactor R • sqrtInvDensity R := by
    funext x
    change stdDensity x *
      (jacobianFactor R * sqrtInvDensity R x / stdDensity x) =
        jacobianFactor R * sqrtInvDensity R x
    rw [mul_comm, ENNReal.div_mul_cancel (stdDensity_ne_zero x) (stdDensity_ne_top x)]
  rw [hdensity, MeasureTheory.withDensity_smul'
    (jacobianFactor R) (sqrtInvDensity R) ENNReal.ofReal_ne_top]
  exact (multivariateGaussian_eq_smul_volume_withDensity hR).symm

private theorem multivariateGaussian_eq_stdGaussian_withDensity_explicit
    {R : Matrix ι ι ℝ} (hR : R.PosDef) :
    (stdGaussian (EuclideanSpace ℝ ι)).withDensity
        (fun x ↦ ENNReal.ofReal ((Real.sqrt R.det)⁻¹ *
          Real.exp (-(x.ofLp ⬝ᵥ (R⁻¹ - 1).mulVec x.ofLp) / 2))) =
      multivariateGaussian 0 R := by
  change (stdGaussian (EuclideanSpace ℝ ι)).withDensity (explicitDensityRatio R) = _
  have hfun : explicitDensityRatio R = rawDensityRatio R := by
    funext x
    exact (rawDensityRatio_eq_explicit hR x).symm
  rw [hfun]
  exact multivariateGaussian_eq_stdGaussian_withDensity_raw hR

section Public

variable {m : ℕ}

/-- The positive-definite Gaussian density ratio relative to product standard Gaussian. -/
def gaussianDensityRatio (R : Matrix (Fin m) (Fin m) ℝ) (x : Coord m) : ℝ :=
  (Real.sqrt R.det)⁻¹ * Real.exp (-(qform (R⁻¹ - 1) x) / 2)

private lemma continuous_gaussianDensityRatio (R : Matrix (Fin m) (Fin m) ℝ) :
    Continuous (gaussianDensityRatio R) := by
  unfold gaussianDensityRatio qform matrixMul
  fun_prop

private lemma gaussianDensityRatio_pos {R : Matrix (Fin m) (Fin m) ℝ}
    (hR : R.PosDef) (x : Coord m) :
    0 < gaussianDensityRatio R x := by
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.2 hR.det_pos)) (Real.exp_pos _)

/-- A positive-definite centered Gaussian has the displayed density relative to product standard
Gaussian measure. -/
theorem multivariateGaussian_eq_stdGaussian_withDensity
    {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef) :
    multivariateGaussian 0 R =
      (stdGaussian (Coord m)).withDensity
        (fun x ↦ ENNReal.ofReal (gaussianDensityRatio R x)) := by
  symm
  simpa only [gaussianDensityRatio, qform_eq_dotProduct, Coord.toFun] using
    multivariateGaussian_eq_stdGaussian_withDensity_explicit hR

private def coordinateBox (L : ℝ) : Set (Coord m) :=
  {x | ∀ i, x i ∈ Set.Icc (-L) L}

private lemma isCompact_coordinateBox (L : ℝ) :
    IsCompact (coordinateBox (m := m) L) := by
  let e : Coord m ≃ₜ (Fin m → ℝ) := PiLp.homeomorph 2 (fun _ : Fin m ↦ ℝ)
  have hfun : IsCompact (Set.univ.pi fun _ : Fin m ↦ Set.Icc (-L) L) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hset : coordinateBox (m := m) L =
      e ⁻¹' (Set.univ.pi fun _ : Fin m ↦ Set.Icc (-L) L) := by
    ext x
    simp [coordinateBox, e, PiLp.homeomorph, WithLp.equiv, Pi.le_def, forall_and]
  rw [hset]
  exact e.isCompact_preimage.mpr hfun

private lemma measurableSet_coordinateBox (L : ℝ) :
    MeasurableSet (coordinateBox (m := m) L) := by
  rw [coordinateBox, Set.setOf_forall]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).measurable

private theorem lintegral_coordinateBox_product_eq_prod
    (f : Fin m → ℝ → ℝ) (hf_meas : ∀ i, Measurable (f i)) (L : ℝ) :
    (∫⁻ x in coordinateBox (m := m) L,
        ∏ i, ENNReal.ofReal (f i (x i)) ∂stdGaussian (Coord m)) =
      ∏ i, ∫⁻ z in Set.Icc (-L) L,
        ENNReal.ofReal (f i z) ∂gaussianReal 0 1 := by
  let G : Coord m → ℝ≥0∞ := fun x ↦ ∏ i, ENNReal.ofReal (f i (x i))
  have hG : Measurable G := by
    apply Finset.measurable_prod Finset.univ
    intro i hi
    exact ENNReal.measurable_ofReal.comp
      ((hf_meas i).comp (EuclideanSpace.proj (𝕜 := ℝ) i).measurable)
  rw [← map_pi_eq_stdGaussian]
  rw [setLIntegral_map (measurableSet_coordinateBox L) hG (by fun_prop)]
  have hpre : (WithLp.toLp 2) ⁻¹' coordinateBox (m := m) L =
      Set.univ.pi fun _ : Fin m ↦ Set.Icc (-L) L := by
    ext x
    simp [coordinateBox, Pi.le_def, forall_and]
  rw [hpre, ← lintegral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)]
  have hindicator : ∀ x : Fin m → ℝ,
      (Set.univ.pi fun _ : Fin m ↦ Set.Icc (-L) L).indicator
          (fun y ↦ G (WithLp.toLp 2 y)) x =
        ∏ i, (Set.Icc (-L) L).indicator (fun z ↦ ENNReal.ofReal (f i z)) (x i) := by
    intro x
    by_cases hx : x ∈ Set.univ.pi fun _ : Fin m ↦ Set.Icc (-L) L
    · rw [Set.indicator_of_mem hx]
      apply Finset.prod_congr rfl
      intro i hi
      rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hx]
      rw [Set.mem_univ_pi] at hx
      push Not at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i)
        (Set.indicator_of_notMem hi _)).symm
  simp_rw [hindicator]
  have hprod :=
    WeakSimplex.Vendor.StatLean.MeasureTheory.lintegral_fintype_prod_eq_prod
      (μ := fun _ : Fin m ↦ gaussianReal 0 1)
      (f := fun i z ↦
        (Set.Icc (-L) L).indicator (fun y ↦ ENNReal.ofReal (f i y)) z)
      (fun i ↦ (ENNReal.measurable_ofReal.comp (hf_meas i)).indicator measurableSet_Icc)
  simpa only [← lintegral_indicator measurableSet_Icc] using hprod

/-- The positive-definite Gaussian density ratio has a strictly positive uniform lower bound on
every centered coordinate box. -/
theorem exists_pos_le_gaussianDensityRatio_on_box
    {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef) (L : ℝ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ x : Coord m, (∀ i, x i ∈ Set.Icc (-L) L) → c ≤ gaussianDensityRatio R x := by
  obtain ⟨c, hc, hle⟩ :=
    (isCompact_coordinateBox (m := m) L).exists_forall_le'
      (continuous_gaussianDensityRatio R).continuousOn
      (fun x _ ↦ gaussianDensityRatio_pos hR x)
  exact ⟨c, hc, fun x hx ↦ hle x hx⟩

private theorem ofReal_mul_prod_setLIntegral_le_lintegral
    {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef) (L : ℝ)
    (f : Fin m → ℝ → ℝ) (hf_meas : ∀ i, Measurable (f i))
    {c : ℝ} (hcle : ∀ x : Coord m,
      (∀ i, x i ∈ Set.Icc (-L) L) → c ≤ gaussianDensityRatio R x) :
    ENNReal.ofReal c *
        (∏ i, ∫⁻ z in Set.Icc (-L) L,
          ENNReal.ofReal (f i z) ∂gaussianReal 0 1) ≤
      ∫⁻ x, ∏ i, ENNReal.ofReal (f i (x i))
        ∂multivariateGaussian (0 : Coord m) R := by
  let F : Coord m → ℝ≥0∞ := fun x ↦ ∏ i, ENNReal.ofReal (f i (x i))
  let rho : Coord m → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (gaussianDensityRatio R x)
  have hF : Measurable F := by
    apply Finset.measurable_prod Finset.univ
    intro i hi
    exact ENNReal.measurable_ofReal.comp
      ((hf_meas i).comp (EuclideanSpace.proj (𝕜 := ℝ) i).measurable)
  have hrho : Measurable rho := by
    exact ENNReal.measurable_ofReal.comp (continuous_gaussianDensityRatio R).measurable
  rw [← lintegral_coordinateBox_product_eq_prod f hf_meas L]
  calc
    ENNReal.ofReal c *
          (∫⁻ x in coordinateBox (m := m) L, F x ∂stdGaussian (Coord m)) =
        ∫⁻ x in coordinateBox (m := m) L,
          ENNReal.ofReal c * F x ∂stdGaussian (Coord m) := by
      rw [lintegral_const_mul _ hF]
    _ ≤ ∫⁻ x in coordinateBox (m := m) L,
          rho x * F x ∂stdGaussian (Coord m) := by
      apply setLIntegral_mono (hrho.mul hF)
      intro x hx
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hcle x hx)) (F x)
    _ ≤ ∫⁻ x, rho x * F x ∂stdGaussian (Coord m) :=
      setLIntegral_le_lintegral _ _
    _ = ∫⁻ x, F x ∂(stdGaussian (Coord m)).withDensity rho := by
      exact (lintegral_withDensity_eq_lintegral_mul _ hrho hF).symm
    _ = ∫⁻ x, F x ∂multivariateGaussian (0 : Coord m) R := by
      rw [show (stdGaussian (Coord m)).withDensity rho =
          multivariateGaussian (0 : Coord m) R by
        simpa only [rho] using (multivariateGaussian_eq_stdGaussian_withDensity hR).symm]

private theorem exists_norm_bound_of_isBounded_range_DensityRatio
    {X : Type*} {f : X → ℝ} (hf : Bornology.IsBounded (Set.range f)) :
    ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).1 hf
  refine ⟨C, fun x ↦ ?_⟩
  simpa [Metric.mem_closedBall, dist_eq_norm] using hC (Set.mem_range_self x)

/-- A pointwise lower bound for the Gaussian density ratio on a centered coordinate box gives the
corresponding product-of-truncated-masses lower bound. -/
theorem mul_prod_setIntegral_le_integral_of_le_gaussianDensityRatio_on_box
    {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef) (L : ℝ)
    (f : Fin m → ℝ → ℝ) (hf_meas : ∀ i, Measurable (f i))
    (hf_nonneg : ∀ i x, 0 ≤ f i x)
    (hf_bounded : ∀ i, Bornology.IsBounded (Set.range (f i)))
    {c : ℝ} (hc : 0 ≤ c)
    (hcle : ∀ x : Coord m,
      (∀ i, x i ∈ Set.Icc (-L) L) → c ≤ gaussianDensityRatio R x) :
    c * (∏ i, ∫ z in Set.Icc (-L) L, f i z ∂gaussianReal 0 1) ≤
      ∫ x, ∏ i, f i (x i) ∂multivariateGaussian (0 : Coord m) R := by
  have hfactor_int (i : Fin m) : Integrable (f i) (gaussianReal 0 1) := by
    obtain ⟨C, hC⟩ := exists_norm_bound_of_isBounded_range_DensityRatio (hf_bounded i)
    have hint := (integrable_const (1 : ℝ) :
      Integrable (fun _ : ℝ ↦ (1 : ℝ)) (gaussianReal 0 1))
    have hmul := hint.bdd_mul (hf_meas i).aestronglyMeasurable
      (Filter.Eventually.of_forall hC)
    simpa using hmul
  choose C hC using fun i ↦ exists_norm_bound_of_isBounded_range_DensityRatio (hf_bounded i)
  have hcoord_meas (i : Fin m) : Measurable (fun x : Coord m ↦ f i (x i)) :=
    (hf_meas i).comp (EuclideanSpace.proj (𝕜 := ℝ) i).measurable
  have hcoord_bound (i : Fin m) : ∀ x : Coord m, ‖f i (x i)‖ ≤ C i :=
    fun x ↦ hC i (x i)
  have hproduct_int_finset (s : Finset (Fin m)) :
      Integrable (fun x : Coord m ↦ ∏ i ∈ s, f i (x i))
        (multivariateGaussian (0 : Coord m) R) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi hs =>
        have hmul := hs.bdd_mul (hcoord_meas i).aestronglyMeasurable
          (Filter.Eventually.of_forall (hcoord_bound i))
        simpa [Finset.prod_insert hi] using hmul
  have hproduct_int :
      Integrable (fun x : Coord m ↦ ∏ i, f i (x i))
        (multivariateGaussian (0 : Coord m) R) := by
    simpa using hproduct_int_finset Finset.univ
  have hproduct_nonneg : ∀ x : Coord m, 0 ≤ ∏ i, f i (x i) :=
    fun x ↦ Finset.prod_nonneg fun i _ ↦ hf_nonneg i (x i)
  have hleft :
      ENNReal.ofReal
          (c * (∏ i, ∫ z in Set.Icc (-L) L, f i z ∂gaussianReal 0 1)) =
        ENNReal.ofReal c *
          (∏ i, ∫⁻ z in Set.Icc (-L) L,
            ENNReal.ofReal (f i z) ∂gaussianReal 0 1) := by
    rw [ENNReal.ofReal_mul hc,
      ENNReal.ofReal_prod_of_nonneg
        (fun i _ ↦ setIntegral_nonneg measurableSet_Icc fun x _ ↦ hf_nonneg i x)]
    apply congrArg (fun t ↦ ENNReal.ofReal c * t)
    apply Finset.prod_congr rfl
    intro i hi
    exact ofReal_integral_eq_lintegral_ofReal (hfactor_int i).integrableOn
      (Filter.Eventually.of_forall (hf_nonneg i))
  have hright :
      ENNReal.ofReal
          (∫ x, ∏ i, f i (x i) ∂multivariateGaussian (0 : Coord m) R) =
        ∫⁻ x, ∏ i, ENNReal.ofReal (f i (x i))
          ∂multivariateGaussian (0 : Coord m) R := by
    rw [ofReal_integral_eq_lintegral_ofReal hproduct_int
      (Filter.Eventually.of_forall hproduct_nonneg)]
    apply lintegral_congr
    intro x
    exact ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hf_nonneg i (x i)
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hproduct_nonneg)).1
  rw [hleft, hright]
  exact ofReal_mul_prod_setLIntegral_le_lintegral hR L f hf_meas hcle

end Public
end WeakSimplex

end
end


-- ===== module Solutions.WSC.LogConcavity.Basic =====
section

/-!
# Elementary log-concavity

This module defines the strict-weight `ℝ≥0∞` log-concavity interface used by the vendored
Prékopa theorem and proves its elementary closure properties.
-/

namespace WeakSimplex

universe u v

open scoped ENNReal

/-- Strict-weight log-concavity for extended-nonnegative-valued functions. -/
def IsLogConcave {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f : E → ℝ≥0∞) : Prop :=
  ∀ ⦃t : ℝ⦄, 0 < t → t < 1 → ∀ x y,
    f x ^ t * f y ^ (1 - t) ≤ f (t • x + (1 - t) • y)

/-- A constant extended-nonnegative-valued function is log-concave. -/
theorem isLogConcave_const
    {E : Type*} [AddCommMonoid E] [Module ℝ E] (c : ℝ≥0∞) :
    IsLogConcave (fun _ : E ↦ c) := by
  intro t ht_pos ht_lt x y
  rw [← ENNReal.rpow_add_of_nonneg t (1 - t) ht_pos.le (sub_nonneg.mpr ht_lt.le)]
  norm_num

/-- A pointwise product of log-concave functions is log-concave. -/
theorem IsLogConcave.mul
    {E : Type*} [AddCommMonoid E] [Module ℝ E] {f g : E → ℝ≥0∞}
    (hf : IsLogConcave f) (hg : IsLogConcave g) :
    IsLogConcave (f * g) := by
  intro t ht_pos ht_lt x y
  rw [Pi.mul_apply, Pi.mul_apply, Pi.mul_apply,
    ENNReal.mul_rpow_of_nonneg _ _ ht_pos.le,
    ENNReal.mul_rpow_of_nonneg _ _ (sub_nonneg.mpr ht_lt.le)]
  calc
    (f x ^ t * g x ^ t) * (f y ^ (1 - t) * g y ^ (1 - t)) =
        (f x ^ t * f y ^ (1 - t)) * (g x ^ t * g y ^ (1 - t)) := by
      ac_rfl
    _ ≤ f (t • x + (1 - t) • y) * g (t • x + (1 - t) • y) :=
      mul_le_mul (hf ht_pos ht_lt x y) (hg ht_pos ht_lt x y) bot_le bot_le

/-- Precomposition by an affine map preserves log-concavity. -/
theorem IsLogConcave.comp_affineMap
    {E G : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup G] [Module ℝ G] {f : G → ℝ≥0∞}
    (hf : IsLogConcave f) (A : E →ᵃ[ℝ] G) :
    IsLogConcave (f ∘ A) := by
  intro t ht_pos ht_lt x y
  have h := hf ht_pos ht_lt (A x) (A y)
  have hA := A.apply_lineMap y x t
  rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module] at hA
  have hA' : A (t • x + (1 - t) • y) = t • A x + (1 - t) • A y := by
    simpa only [add_comm] using hA
  simpa only [Function.comp_apply, hA'] using h

end WeakSimplex


end


-- ===== module Solutions.WSC.Vendor.StatLean.PrekopaLeindler =====
section

/-!
Vendored from StatLean commit `31c61ed887bf3be0def314a3b3e5375d203b5ba1`, original path
`StatLean/AsymptoticStatistics/ForMathlib/PrekopaLeindler.lean` (Apache-2.0).

Port changes are limited to seven Lean 4.31 syntax repairs from `zero_le _` to `zero_le`
and namespace isolation. The proof and theorem statements otherwise match upstream.
-/

/-!
Asymptotic Statistics — Prékopa-Leindler inequality.

The functional generalisation of Brunn-Minkowski. Foundational tool for
log-concave measure theory; the route by which we prove Anderson's lemma
(`ForMathlib/Anderson.lean`) for multivariate Gaussian shifts.

Mathlib has neither Prékopa-Leindler nor Brunn-Minkowski directly. We build
the 1D form first, then n-dim by induction over Fubini (each marginal is
log-concave by 1D PL applied fibre-wise).

This file is statement-first for the substantive content (1D Brunn-Minkowski
remains the keystone gap). The proof of `prekopaLeindler_1d` itself is
assembled from named sub-helpers, so closing those helpers closes the
top-level theorem mechanically.
-/

open MeasureTheory Set
open scoped ENNReal NNReal Pointwise Topology

namespace WeakSimplex.Vendor.StatLean

namespace AsymptoticStatistics

/-! ## 1D Prékopa-Leindler — sub-helpers

The 1D PL proof factors as four steps, exposed as named sub-helpers so each
gap is locally identifiable:

1. **Level-set inclusion** (`prekopaLeindler_1d_levelInclusion`): for `α > 0`,
   `t • {f > α} + (1-t) • {g > α} ⊆ {h > α}`, via the pointwise hypothesis
   on `h` and the trivial identity `α^t · α^(1-t) = α`.

2. **1D Brunn-Minkowski** (`oneDim_brunn_minkowski_le`, ⬜ keystone gap): for
   nonempty measurable `A, B ⊆ ℝ` with `A + B ⊆ C` measurable,
   `volume A + volume B ≤ volume C`. The Mathlib gap.

3. **Level-measure bound** (`prekopaLeindler_1d_levelMeasureBound`):
   combines (1) + (2) + smul-set scaling
   (`Measure.addHaar_smul_of_nonneg` with `finrank ℝ ℝ = 1`) to give
   `t · m({f>α}) + (1-t) · m({g>α}) ≤ m({h>α})` for `α > 0`.

4. **Integral assembly**: layer-cake on ENNReal-valued functions
   (`lintegral_eq_lintegral_meas_lt_ennreal`, reducible from Mathlib's
   ℝ-valued form via truncation + MCT) plus weighted AM-GM lifted to ENNReal
   (`ennreal_geom_mean_le_arith_mean2_weighted`, lifted from
   `Real.geom_mean_le_arith_mean2_weighted`).
-/

/-- **Level-set inclusion (1D PL).**

For `t ∈ (0, 1)` and finite `α > 0`, if `f, g, h : ℝ → ℝ≥0∞` satisfy the PL
pointwise hypothesis, then for `x ∈ {f > α}` and `y ∈ {g > α}`:
  `h(t x + (1-t) y) ≥ f(x)^t · g(y)^(1-t) > α^t · α^(1-t) = α`.

Equivalently:
  `t • {x | α < f x} + (1-t) • {y | α < g y} ⊆ {z | α < h z}`. -/
private theorem prekopaLeindler_1d_levelInclusion
    {f g h : ℝ → ℝ≥0∞}
    {t : ℝ} (ht_pos : 0 < t) (ht_lt : t < 1)
    (h_le : ∀ x y : ℝ,
      f x ^ t * g y ^ (1 - t) ≤ h (t * x + (1 - t) * y))
    {α : ℝ≥0∞} (hα_pos : 0 < α) (hα_top : α ≠ ⊤) :
    t • {x | α < f x} + (1 - t) • {y | α < g y} ⊆ {z | α < h z} := by
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt
  rintro z hz
  rw [Set.mem_add] at hz
  obtain ⟨_, hu, _, hv, rfl⟩ := hz
  rw [Set.mem_smul_set] at hu hv
  obtain ⟨x, hx, rfl⟩ := hu
  obtain ⟨y, hy, rfl⟩ := hv
  -- `hx : α < f x`, `hy : α < g y`. Goal: `α < h (t * x + (1 - t) * y)`.
  simp only [smul_eq_mul, Set.mem_setOf_eq] at hx hy ⊢
  -- Step 1: `α = α ^ t * α ^ (1 - t)` (using `α ∈ (0, ∞)`).
  have h_alpha_split : α = α ^ t * α ^ (1 - t) := by
    rw [← ENNReal.rpow_add t (1 - t) hα_pos.ne' hα_top]
    have ht_one : t + (1 - t) = (1 : ℝ) := by ring
    rw [ht_one, ENNReal.rpow_one]
  -- Step 2: `α ^ t < f(x) ^ t` and `α ^ (1-t) < g(y) ^ (1-t)`.
  have h1 : α ^ t < f x ^ t := ENNReal.rpow_lt_rpow hx ht_pos
  have h2 : α ^ (1 - t) < g y ^ (1 - t) := ENNReal.rpow_lt_rpow hy h1t_pos
  -- Step 3: multiply.
  have h3 : α ^ t * α ^ (1 - t) < f x ^ t * g y ^ (1 - t) := ENNReal.mul_lt_mul h1 h2
  -- Step 4: chain with the PL hypothesis at (x, y).
  calc α = α ^ t * α ^ (1 - t) := h_alpha_split
    _ < f x ^ t * g y ^ (1 - t) := h3
    _ ≤ h (t * x + (1 - t) * y) := h_le x y

/-- **1D Brunn-Minkowski (compact case).**

For nonempty compact `K_A, K_B ⊆ ℝ`:
$$\text{vol}(K_A) + \text{vol}(K_B) \le \text{vol}(K_A + K_B).$$

**Proof**: let `a := sSup K_A` and `b := sInf K_B` (attained on compact). Then
`K_A ⊆ Iic a` and `K_B ⊆ Ici b`. Define translates `U := K_A + {b}` and
`V := {a} + K_B`. Both `U, V ⊆ K_A + K_B` (using `b ∈ K_B`, `a ∈ K_A`). Then:
- `U ⊆ Iic (a + b)`, `V ⊆ Ici (a + b)`, so `U ∩ V ⊆ {a + b}`, hence
  `vol(U ∩ V) = 0` (Lebesgue is non-atomic).
- `vol U = vol K_A`, `vol V = vol K_B` by translation invariance.
- `vol(U ∪ V) + vol(U ∩ V) = vol U + vol V`, so `vol(U ∪ V) = vol U + vol V`.
- `U ∪ V ⊆ K_A + K_B`, hence `vol(K_A + K_B) ≥ vol(U ∪ V) = vol K_A + vol K_B`.
-/
private lemma oneDim_brunn_minkowski_compact_le
    {K_A K_B : Set ℝ}
    (hA_compact : IsCompact K_A) (hB_compact : IsCompact K_B)
    (hA_ne : K_A.Nonempty) (hB_ne : K_B.Nonempty) :
    volume K_A + volume K_B ≤ volume (K_A + K_B) := by
  -- `a := sup K_A`, `b := inf K_B`, both attained on compact.
  set a := sSup K_A with ha_def
  set b := sInf K_B with hb_def
  have ha_mem : a ∈ K_A := hA_compact.sSup_mem hA_ne
  have hb_mem : b ∈ K_B := hB_compact.sInf_mem hB_ne
  have hA_le_a : ∀ x ∈ K_A, x ≤ a :=
    fun x hx => le_csSup hA_compact.bddAbove hx
  have hB_ge_b : ∀ y ∈ K_B, b ≤ y :=
    fun y hy => csInf_le hB_compact.bddBelow hy
  -- Translates: `U := K_A + {b}`, `V := {a} + K_B`.
  set U : Set ℝ := K_A + {b} with hU_def
  set V : Set ℝ := {a} + K_B with hV_def
  -- Both `U, V ⊆ K_A + K_B`.
  have hU_sub_AB : U ⊆ K_A + K_B := by
    rintro _ ⟨x, hx, _, rfl, rfl⟩
    exact ⟨x, hx, b, hb_mem, rfl⟩
  have hV_sub_AB : V ⊆ K_A + K_B := by
    rintro _ ⟨_, rfl, y, hy, rfl⟩
    exact ⟨a, ha_mem, y, hy, rfl⟩
  -- `vol U = vol K_A` via translation invariance.
  have hU_vol : volume U = volume K_A := by
    rw [hU_def, Set.add_singleton, Set.image_add_right]
    exact MeasureTheory.measure_preimage_add_right volume (-b) K_A
  -- `vol V = vol K_B`.
  have hV_vol : volume V = volume K_B := by
    rw [hV_def, Set.singleton_add, Set.image_add_left]
    exact MeasureTheory.measure_preimage_add volume (-a) K_B
  -- `U ⊆ Iic (a + b)`.
  have hU_sub_Iic : U ⊆ Set.Iic (a + b) := by
    rintro _ ⟨x, hx, _, rfl, rfl⟩
    have := hA_le_a x hx
    simp only [Set.mem_Iic]
    linarith
  -- `V ⊆ Ici (a + b)`.
  have hV_sub_Ici : V ⊆ Set.Ici (a + b) := by
    rintro _ ⟨_, rfl, y, hy, rfl⟩
    have := hB_ge_b y hy
    simp only [Set.mem_Ici]
    linarith
  -- `U ∩ V ⊆ {a + b}`.
  have h_inter_sub : U ∩ V ⊆ {a + b} := by
    rintro z ⟨hzU, hzV⟩
    have h1 := hU_sub_Iic hzU
    have h2 := hV_sub_Ici hzV
    simp only [Set.mem_Iic] at h1
    simp only [Set.mem_Ici] at h2
    simp only [Set.mem_singleton_iff]
    linarith
  -- `vol(U ∩ V) ≤ vol{a+b} = 0`.
  have h_inter_zero : volume (U ∩ V) = 0 := by
    apply le_antisymm _ zero_le
    calc volume (U ∩ V)
        ≤ volume ({a + b} : Set ℝ) := MeasureTheory.measure_mono h_inter_sub
      _ = 0 := MeasureTheory.measure_singleton (a + b)
  -- `vol(U ∪ V) + vol(U ∩ V) = vol U + vol V` (inclusion-exclusion).
  -- Need `MeasurableSet V`. `V = {a} + K_B`, where `K_B` compact (so closed,
  -- measurable) and `{a}` measurable, but the Minkowski sum need not be.
  -- Workaround: `V = (· + a) '' K_B` (after rewriting via singleton + comm),
  -- which is the image of compact `K_B` under continuous `(· + a)`, hence
  -- compact, hence closed, hence measurable.
  have hV_meas : MeasurableSet V := by
    rw [hV_def, Set.singleton_add, Set.image_add_left]
    exact (hB_compact.measurableSet).preimage (measurable_const_add (-a))
  have h_inc_excl : volume (U ∪ V) + volume (U ∩ V) = volume U + volume V :=
    MeasureTheory.measure_union_add_inter U hV_meas
  -- `vol(U ∪ V) ≤ vol(K_A + K_B)` via monotonicity.
  have h_union_sub : U ∪ V ⊆ K_A + K_B := Set.union_subset hU_sub_AB hV_sub_AB
  have h_union_le : volume (U ∪ V) ≤ volume (K_A + K_B) :=
    MeasureTheory.measure_mono h_union_sub
  -- Assemble: `vol K_A + vol K_B = vol U + vol V = vol(U∪V) + vol(U∩V)
  --            = vol(U∪V) + 0 ≤ vol(K_A + K_B)`.
  calc volume K_A + volume K_B
      = volume U + volume V := by rw [hU_vol, hV_vol]
    _ = volume (U ∪ V) + volume (U ∩ V) := h_inc_excl.symm
    _ = volume (U ∪ V) + 0 := by rw [h_inter_zero]
    _ = volume (U ∪ V) := add_zero _
    _ ≤ volume (K_A + K_B) := h_union_le

/-- **1D Brunn-Minkowski (outer-measure form, sufficient for PL).**

For nonempty Lebesgue-measurable `A, B ⊆ ℝ` and any measurable `C ⊇ A + B`:
$$\text{vol}(A) + \text{vol}(B) \le \text{vol}(C).$$

**Proof**: reduce to compact via inner regularity. For any `ε > 0`, find
compact `K_A ⊆ A, K_B ⊆ B` with `vol A < vol K_A + ε / 2,
vol B < vol K_B + ε / 2`. Then `K_A + K_B ⊆ A + B ⊆ C`, and by the compact
case, `vol K_A + vol K_B ≤ vol(K_A + K_B) ≤ vol C`. Hence
`vol A + vol B ≤ vol K_A + ε/2 + vol K_B + ε/2 ≤ vol C + ε`. Take `ε → 0`.

The `vol A = ⊤` case is handled separately (then `vol K_A → ⊤`, so
`vol C = ⊤`). -/
private theorem oneDim_brunn_minkowski_le
    {A B C : Set ℝ}
    (hA_meas : MeasurableSet A) (hB_meas : MeasurableSet B)
    (_hC_meas : MeasurableSet C)
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty)
    (hAB_sub : A + B ⊆ C) :
    volume A + volume B ≤ volume C := by
  -- Pre-step: trivial case `vol A = 0`.
  -- Then `{a₀} + B ⊆ A + B ⊆ C` gives `vol B ≤ vol C`, hence the bound.
  by_cases hA_zero : volume A = 0
  · obtain ⟨a₀, ha₀⟩ := hA_ne
    have h_aB_sub_C : ({a₀} : Set ℝ) + B ⊆ C := fun z ⟨_, rfl, y, hy, hyz⟩ =>
      hAB_sub ⟨a₀, ha₀, y, hy, hyz⟩
    have h_aB_eq : volume (({a₀} : Set ℝ) + B) = volume B := by
      rw [Set.singleton_add, Set.image_add_left]
      exact MeasureTheory.measure_preimage_add volume (-a₀) B
    rw [hA_zero, zero_add]
    calc volume B = volume (({a₀} : Set ℝ) + B) := h_aB_eq.symm
      _ ≤ volume C := MeasureTheory.measure_mono h_aB_sub_C
  -- Pre-step: trivial case `vol B = 0`. Symmetric.
  by_cases hB_zero : volume B = 0
  · obtain ⟨b₀, hb₀⟩ := hB_ne
    have h_Ab_sub_C : A + ({b₀} : Set ℝ) ⊆ C := fun z ⟨x, hx, _, rfl, hxz⟩ =>
      hAB_sub ⟨x, hx, b₀, hb₀, hxz⟩
    have h_Ab_eq : volume (A + ({b₀} : Set ℝ)) = volume A := by
      rw [Set.add_singleton, Set.image_add_right]
      exact MeasureTheory.measure_preimage_add_right volume (-b₀) A
    rw [hB_zero, add_zero]
    calc volume A = volume (A + ({b₀} : Set ℝ)) := h_Ab_eq.symm
      _ ≤ volume C := MeasureTheory.measure_mono h_Ab_sub_C
  -- Edge case `vol A = ⊤`: show `vol C = ⊤` via inner regularity.
  -- For each compact `K_A ⊆ A`, `K_A + {b₀} ⊆ A + B ⊆ C` with same volume,
  -- so `vol C ≥ ⨆ K compact ⊆ A, vol K = vol A = ⊤`.
  by_cases hA_top : volume A = ⊤
  · obtain ⟨b₀, hb₀⟩ := hB_ne
    suffices h_C_top : volume C = ⊤ by
      rw [hA_top, h_C_top]; exact le_top
    apply top_le_iff.mp
    have h_inner :
        volume A = ⨆ (K : Set ℝ), ⨆ (_ : K ⊆ A), ⨆ (_ : IsCompact K), volume K :=
      MeasureTheory.Measure.InnerRegularWRT.measure_eq_iSup
        MeasureTheory.Measure.InnerRegular.innerRegular hA_meas
    calc (⊤ : ℝ≥0∞)
        = volume A := hA_top.symm
      _ = ⨆ (K : Set ℝ), ⨆ (_ : K ⊆ A), ⨆ (_ : IsCompact K), volume K := h_inner
      _ ≤ volume C := by
          refine iSup_le fun K_A => iSup_le fun hK_A_sub => iSup_le fun _ => ?_
          have h_KA_b0_sub : K_A + ({b₀} : Set ℝ) ⊆ C :=
            fun z ⟨x, hx, _, rfl, hxz⟩ => hAB_sub ⟨x, hK_A_sub hx, b₀, hb₀, hxz⟩
          have h_KA_b0_eq : volume (K_A + ({b₀} : Set ℝ)) = volume K_A := by
            rw [Set.add_singleton, Set.image_add_right]
            exact MeasureTheory.measure_preimage_add_right volume (-b₀) K_A
          calc volume K_A
              = volume (K_A + ({b₀} : Set ℝ)) := h_KA_b0_eq.symm
            _ ≤ volume C := MeasureTheory.measure_mono h_KA_b0_sub
  -- Symmetric to vol A = ⊤ case.
  by_cases hB_top : volume B = ⊤
  · obtain ⟨a₀, ha₀⟩ := hA_ne
    suffices h_C_top : volume C = ⊤ by
      rw [hB_top, h_C_top]; exact le_top
    apply top_le_iff.mp
    have h_inner :
        volume B = ⨆ (K : Set ℝ), ⨆ (_ : K ⊆ B), ⨆ (_ : IsCompact K), volume K :=
      MeasureTheory.Measure.InnerRegularWRT.measure_eq_iSup
        MeasureTheory.Measure.InnerRegular.innerRegular hB_meas
    calc (⊤ : ℝ≥0∞)
        = volume B := hB_top.symm
      _ = ⨆ (K : Set ℝ), ⨆ (_ : K ⊆ B), ⨆ (_ : IsCompact K), volume K := h_inner
      _ ≤ volume C := by
          refine iSup_le fun K_B => iSup_le fun hK_B_sub => iSup_le fun _ => ?_
          have h_a0_KB_sub : ({a₀} : Set ℝ) + K_B ⊆ C :=
            fun z ⟨_, rfl, y, hy, hyz⟩ => hAB_sub ⟨a₀, ha₀, y, hK_B_sub hy, hyz⟩
          have h_a0_KB_eq : volume (({a₀} : Set ℝ) + K_B) = volume K_B := by
            rw [Set.singleton_add, Set.image_add_left]
            exact MeasureTheory.measure_preimage_add volume (-a₀) K_B
          calc volume K_B
              = volume (({a₀} : Set ℝ) + K_B) := h_a0_KB_eq.symm
            _ ≤ volume C := MeasureTheory.measure_mono h_a0_KB_sub
  -- Both finite, both nonzero. Use ε-approximation.
  -- Key: with vol A > 0 and vol A < ⊤, can pick K_A nonempty (vol K_A > 0).
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _hC_top
  -- Pick δ small enough that `vol K_A + δ < vol A` is impossible (so K_A
  -- nonempty automatic). Concretely: δ := min(ε/2, vol A / 2, vol B / 2).
  -- Simpler: just take δ := ε/2 and handle empty K_A by direct bound.
  set δ : ℝ≥0∞ := (ε : ℝ≥0∞) / 2 with hδ_def
  have hδ_pos : (0 : ℝ≥0∞) < δ := by
    rw [hδ_def]
    refine ENNReal.div_pos ?_ (by norm_num)
    exact_mod_cast hε.ne'
  have hδ_ne : δ ≠ 0 := hδ_pos.ne'
  have hδ_le : δ ≤ ε := by
    rw [hδ_def]; exact ENNReal.half_le_self
  -- Inner regularity for A and B.
  obtain ⟨K_A, hK_A_sub, hK_A_compact, hK_A_lt⟩ :=
    hA_meas.exists_isCompact_lt_add hA_top hδ_ne
  obtain ⟨K_B, hK_B_sub, hK_B_compact, hK_B_lt⟩ :=
    hB_meas.exists_isCompact_lt_add hB_top hδ_ne
  -- Empty K_A case: handle via vol A < δ ≤ ε bound.
  rcases K_A.eq_empty_or_nonempty with hKA_empty | hKA_ne
  · -- `vol K_A = 0`, so `vol A < δ`. Combined with `vol B ≤ vol C` gives the bound.
    rw [hKA_empty, MeasureTheory.measure_empty, zero_add] at hK_A_lt
    -- vol A < δ ≤ ε
    have hA_le_ε : volume A ≤ (ε : ℝ≥0∞) := le_trans hK_A_lt.le hδ_le
    -- vol B ≤ vol C: pick a₀ ∈ A, {a₀} + B ⊆ C, measure-preserving.
    obtain ⟨a₀, ha₀⟩ := hA_ne
    have h_aB_sub_C : ({a₀} : Set ℝ) + B ⊆ C := fun z ⟨_, rfl, y, hy, hyz⟩ =>
      hAB_sub ⟨a₀, ha₀, y, hy, hyz⟩
    have h_aB_eq : volume (({a₀} : Set ℝ) + B) = volume B := by
      rw [Set.singleton_add, Set.image_add_left]
      exact MeasureTheory.measure_preimage_add volume (-a₀) B
    have hB_le_C : volume B ≤ volume C := by
      rw [← h_aB_eq]; exact MeasureTheory.measure_mono h_aB_sub_C
    calc volume A + volume B ≤ (ε : ℝ≥0∞) + volume C := add_le_add hA_le_ε hB_le_C
      _ = volume C + (ε : ℝ≥0∞) := add_comm _ _
  rcases K_B.eq_empty_or_nonempty with hKB_empty | hKB_ne
  · -- Symmetric to the empty K_A case.
    rw [hKB_empty, MeasureTheory.measure_empty, zero_add] at hK_B_lt
    have hB_le_ε : volume B ≤ (ε : ℝ≥0∞) := le_trans hK_B_lt.le hδ_le
    obtain ⟨b₀, hb₀⟩ := hB_ne
    have h_Ab_sub_C : A + ({b₀} : Set ℝ) ⊆ C := fun z ⟨x, hx, _, rfl, hxz⟩ =>
      hAB_sub ⟨x, hx, b₀, hb₀, hxz⟩
    have h_Ab_eq : volume (A + ({b₀} : Set ℝ)) = volume A := by
      rw [Set.add_singleton, Set.image_add_right]
      exact MeasureTheory.measure_preimage_add_right volume (-b₀) A
    have hA_le_C : volume A ≤ volume C := by
      rw [← h_Ab_eq]; exact MeasureTheory.measure_mono h_Ab_sub_C
    exact add_le_add hA_le_C hB_le_ε
  · -- Generic case: both K_A, K_B nonempty.
    have hKAB_sub : K_A + K_B ⊆ C :=
      fun z ⟨x, hx, y, hy, hxyz⟩ =>
        hAB_sub ⟨x, hK_A_sub hx, y, hK_B_sub hy, hxyz⟩
    have h_compact_bm := oneDim_brunn_minkowski_compact_le
      hK_A_compact hK_B_compact hKA_ne hKB_ne
    have h_KAKB_le_C : volume (K_A + K_B) ≤ volume C :=
      MeasureTheory.measure_mono hKAB_sub
    -- `vol A + vol B ≤ (vol K_A + δ) + (vol K_B + δ) ≤ vol C + 2δ ≤ vol C + ε`.
    have h_2δ_le_ε : (2 : ℝ≥0∞) * δ ≤ (ε : ℝ≥0∞) := by
      rw [hδ_def]; exact ENNReal.mul_div_le
    calc volume A + volume B
        ≤ (volume K_A + δ) + (volume K_B + δ) := by gcongr
      _ = (volume K_A + volume K_B) + (δ + δ) := by ring
      _ = (volume K_A + volume K_B) + 2 * δ := by ring
      _ ≤ volume C + 2 * δ := by
          gcongr
          exact le_trans h_compact_bm h_KAKB_le_C
      _ ≤ volume C + (ε : ℝ≥0∞) := by gcongr

/-- **Level-measure bound (1D PL, both level sets nonempty).**

For `α ∈ (0, ∞)` with both `A_α := {x | α < f x}` and `B_α := {y | α < g y}`
nonempty:
$$t \cdot \text{vol}(A_\alpha) + (1-t) \cdot \text{vol}(B_\alpha)
  \;\le\; \text{vol}(\{z \mid \alpha < h(z)\}).$$

Combines `prekopaLeindler_1d_levelInclusion` (set inclusion) +
`oneDim_brunn_minkowski_le` (BM measure inequality) +
`Measure.addHaar_smul_of_nonneg` (smul scaling: `vol(c • s) = ofReal(c) * vol(s)`
for `c ≥ 0` since `finrank ℝ ℝ = 1`).

Note: requires both level sets nonempty (positive measure). The case where
one is empty (i.e., `α ≥ ess-sup` of one of `f, g`) is handled by reduction
to `ess-sup f = ess-sup g` via prior rescaling of `f, g, h` — currently
folded into the assembly's general edge-case bookkeeping. -/
private theorem prekopaLeindler_1d_levelMeasureBound
    {f g h : ℝ → ℝ≥0∞}
    (hf_meas : Measurable f) (hg_meas : Measurable g) (hh_meas : Measurable h)
    {t : ℝ} (ht_pos : 0 < t) (ht_lt : t < 1)
    (h_le : ∀ x y : ℝ,
      f x ^ t * g y ^ (1 - t) ≤ h (t * x + (1 - t) * y))
    {α : ℝ≥0∞} (hα_pos : 0 < α) (hα_top : α ≠ ⊤)
    (hA_ne : ({x | α < f x} : Set ℝ).Nonempty)
    (hB_ne : ({y | α < g y} : Set ℝ).Nonempty) :
    ENNReal.ofReal t * volume {x | α < f x}
      + ENNReal.ofReal (1 - t) * volume {y | α < g y}
      ≤ volume {z | α < h z} := by
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt
  set A : Set ℝ := {x | α < f x} with hA_def
  set B : Set ℝ := {y | α < g y} with hB_def
  set C : Set ℝ := {z | α < h z} with hC_def
  -- Level sets are measurable via `f, g, h` measurable + `Ioi α` measurable.
  have hA_meas : MeasurableSet A := hf_meas measurableSet_Ioi
  have hB_meas : MeasurableSet B := hg_meas measurableSet_Ioi
  have hC_meas : MeasurableSet C := hh_meas measurableSet_Ioi
  -- Inclusion: `t • A + (1 - t) • B ⊆ C` from level-set inclusion helper.
  have h_incl : t • A + (1 - t) • B ⊆ C :=
    prekopaLeindler_1d_levelInclusion ht_pos ht_lt h_le hα_pos hα_top
  -- Smul-set measurability (uses `t ≠ 0`).
  have htA_meas : MeasurableSet (t • A) :=
    hA_meas.const_smul_of_ne_zero ht_pos.ne'
  have h1tB_meas : MeasurableSet ((1 - t) • B) :=
    hB_meas.const_smul_of_ne_zero h1t_pos.ne'
  -- Smul-set nonempty.
  have htA_ne : (t • A).Nonempty := Set.smul_set_nonempty.mpr hA_ne
  have h1tB_ne : ((1 - t) • B).Nonempty := Set.smul_set_nonempty.mpr hB_ne
  -- 1D BM applied to `t • A`, `(1-t) • B`, `C`.
  have h_bm : volume (t • A) + volume ((1 - t) • B) ≤ volume C :=
    oneDim_brunn_minkowski_le htA_meas h1tB_meas hC_meas htA_ne h1tB_ne h_incl
  -- Smul-set measure scaling: `vol(c • S) = ofReal c * vol(S)` for `c ≥ 0`,
  -- since `finrank ℝ ℝ = 1`.
  have h_finrank : Module.finrank ℝ ℝ = 1 := CommSemiring.finrank_self ℝ
  have h_smul_t : volume (t • A) = ENNReal.ofReal t * volume A := by
    rw [Measure.addHaar_smul_of_nonneg volume ht_pos.le A, h_finrank, pow_one]
  have h_smul_1t : volume ((1 - t) • B) = ENNReal.ofReal (1 - t) * volume B := by
    rw [Measure.addHaar_smul_of_nonneg volume h1t_pos.le B, h_finrank, pow_one]
  rw [← h_smul_t, ← h_smul_1t]
  exact h_bm

/-- **Layer-cake for ENNReal-valued lintegral.**

For measurable `f : ℝ → ℝ≥0∞`,
$$\int^- f \, d\lambda
  \;=\; \int^-_{\alpha \in (0, \infty)} \lambda(\{x \mid \alpha < f(x)\})
  \, d\alpha.$$

Mathlib has this for `f : α → ℝ` (`MeasureTheory.lintegral_eq_lintegral_meas_lt`)
but not directly for ENNReal-valued `f`. Derived here via truncation
`f_n := f ⊓ n` + monotone convergence on both sides + Mathlib's ℝ-valued
form applied to `f_n.toReal` per `n`. -/
private theorem lintegral_eq_lintegral_meas_lt_ennreal
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x = ∫⁻ α in Ioi (0 : ℝ), volume {x | ENNReal.ofReal α < f x} := by
  -- Truncation: `fN n x := f x ⊓ n` is bounded, monotone in `n`, sup = `f`.
  set fN : ℕ → ℝ → ℝ≥0∞ := fun n x => f x ⊓ (n : ℝ≥0∞) with hfN_def
  have hfN_meas : ∀ n, Measurable (fN n) :=
    fun n => hf.inf measurable_const
  have hfN_lt_top : ∀ n x, fN n x ≠ ⊤ :=
    fun n x => ne_top_of_le_ne_top ENNReal.coe_ne_top inf_le_right
  have hfN_mono : Monotone fN := by
    intro m n hmn x
    exact inf_le_inf_left _ (by exact_mod_cast hmn)
  have hfN_iSup_eq : ∀ x, ⨆ n, fN n x = f x := fun x => by
    simp only [fN]
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  -- LHS via MCT.
  have hLHS : ∫⁻ x, f x = ⨆ n, ∫⁻ x, fN n x := by
    rw [← MeasureTheory.lintegral_iSup hfN_meas hfN_mono]
    exact MeasureTheory.lintegral_congr fun x => (hfN_iSup_eq x).symm
  -- For each `n`, layer cake on `fN n` via Mathlib's ℝ-version + transfer
  -- `ENNReal.ofReal ((fN n x).toReal) = fN n x` (using `fN n x ≠ ⊤`).
  have h_per_n : ∀ n, ∫⁻ x, fN n x =
      ∫⁻ α in Ioi (0 : ℝ), volume {x | ENNReal.ofReal α < fN n x} := by
    intro n
    have h_eq : ∫⁻ x, fN n x = ∫⁻ x, ENNReal.ofReal ((fN n x).toReal) :=
      MeasureTheory.lintegral_congr fun x => (ENNReal.ofReal_toReal (hfN_lt_top n x)).symm
    rw [h_eq, MeasureTheory.lintegral_eq_lintegral_meas_lt volume
        (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
        ((hfN_meas n).ennreal_toReal.aemeasurable)]
    -- Goal: `∫⁻ α in Ioi 0, vol {x | α < (fN n x).toReal}
    --      = ∫⁻ α in Ioi 0, vol {x | ENNReal.ofReal α < fN n x}`.
    apply MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi
    intro α hα
    have hα_nn : (0 : ℝ) ≤ α := le_of_lt hα
    change volume {x | α < (fN n x).toReal}
        = volume {x | ENNReal.ofReal α < fN n x}
    congr 1
    ext x
    simp only [Set.mem_setOf_eq]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hα_nn).mpr h
      rwa [ENNReal.ofReal_toReal (hfN_lt_top n x)] at this
    · have h' : ENNReal.ofReal α < ENNReal.ofReal ((fN n x).toReal) := by
        rwa [ENNReal.ofReal_toReal (hfN_lt_top n x)]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hα_nn).mp h'
  -- RHS: rewrite `vol{ofReal α < f x}` as `⨆ n vol{ofReal α < fN n x}` via
  -- `Monotone.measure_iUnion` + `⋃ n {ofReal α < fN n x} = {ofReal α < f x}`,
  -- then swap iSup with `∫⁻ α` via MCT.
  have h_set_mono : ∀ α : ℝ,
      Monotone fun n : ℕ => {x | ENNReal.ofReal α < fN n x} := by
    intro α m n hmn x hx
    exact lt_of_lt_of_le hx (hfN_mono hmn x)
  have h_set_iUnion : ∀ α : ℝ,
      ⋃ n : ℕ, {x | ENNReal.ofReal α < fN n x}
        = {x | ENNReal.ofReal α < f x} := by
    intro α
    ext x
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    refine ⟨fun ⟨n, hn⟩ => lt_of_lt_of_le hn (le_trans inf_le_left le_rfl), ?_⟩
    intro hx
    rw [← hfN_iSup_eq x] at hx
    exact lt_iSup_iff.mp hx
  -- Measurability of `α ↦ vol {ofReal α < fN n x}`: use Tonelli's
  -- measurability lemma `measurable_measure_prodMk_left`.
  have h_meas_vol : ∀ n,
      Measurable fun α : ℝ => volume {x | ENNReal.ofReal α < fN n x} := by
    intro n
    -- The set `{(α, x) | ofReal α < fN n x}` is measurable in `ℝ × ℝ`.
    have h_set_meas : MeasurableSet
        {p : ℝ × ℝ | ENNReal.ofReal p.1 < fN n p.2} :=
      measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_fst)
        ((hfN_meas n).comp measurable_snd)
    -- Apply `measurable_measure_prodMk_left` to volume on `ℝ` (sfinite).
    exact measurable_measure_prodMk_left h_set_meas
  have hRHS : ∫⁻ α in Ioi (0 : ℝ), volume {x | ENNReal.ofReal α < f x}
        = ⨆ n, ∫⁻ α in Ioi (0 : ℝ), volume {x | ENNReal.ofReal α < fN n x} := by
    rw [show (fun α => volume {x | ENNReal.ofReal α < f x})
          = fun α => ⨆ n, volume {x | ENNReal.ofReal α < fN n x} from
        funext fun α => by rw [← h_set_iUnion α,
          (h_set_mono α).measure_iUnion]]
    exact MeasureTheory.lintegral_iSup (fun n => h_meas_vol n)
      (fun m n hmn α => MeasureTheory.measure_mono (h_set_mono α hmn))
  rw [hLHS, hRHS]
  exact iSup_congr h_per_n

/-- **ENNReal weighted AM-GM (2-form).**

For `t ∈ (0, 1)` and `a, b : ℝ≥0∞`:
$$a^t \cdot b^{1-t} \;\le\; t \cdot a + (1-t) \cdot b.$$

Lifted from `Real.geom_mean_le_arith_mean2_weighted` via `toReal`/`ofReal`,
with `⊤` edge cases handled by absorbing into RHS. -/
private theorem ennreal_geom_mean_le_arith_mean2_weighted
    {t : ℝ} (ht_pos : 0 < t) (ht_lt : t < 1)
    (a b : ℝ≥0∞) :
    a ^ t * b ^ (1 - t) ≤ ENNReal.ofReal t * a + ENNReal.ofReal (1 - t) * b := by
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt
  by_cases ha : a = ⊤
  · subst ha
    have h_rhs : ENNReal.ofReal t * ⊤ + ENNReal.ofReal (1 - t) * b = ⊤ := by
      have : ENNReal.ofReal t ≠ 0 := by
        rw [Ne, ENNReal.ofReal_eq_zero]; linarith
      simp [ENNReal.mul_top this]
    rw [h_rhs]; exact le_top
  by_cases hb : b = ⊤
  · subst hb
    have h_rhs : ENNReal.ofReal t * a + ENNReal.ofReal (1 - t) * ⊤ = ⊤ := by
      have : ENNReal.ofReal (1 - t) ≠ 0 := by
        rw [Ne, ENNReal.ofReal_eq_zero]; linarith
      simp [ENNReal.mul_top this]
    rw [h_rhs]; exact le_top
  -- Both finite; lift to Real.
  set A : ℝ := a.toReal with hA_def
  set B : ℝ := b.toReal with hB_def
  have hA_nn : (0 : ℝ) ≤ A := ENNReal.toReal_nonneg
  have hB_nn : (0 : ℝ) ≤ B := ENNReal.toReal_nonneg
  have hofa : ENNReal.ofReal A = a := ENNReal.ofReal_toReal ha
  have hofb : ENNReal.ofReal B = b := ENNReal.ofReal_toReal hb
  have h_real : A ^ t * B ^ (1 - t) ≤ t * A + (1 - t) * B :=
    Real.geom_mean_le_arith_mean2_weighted ht_pos.le h1t_pos.le hA_nn hB_nn
      (by linarith)
  have hAt_nn : (0 : ℝ) ≤ A ^ t := Real.rpow_nonneg hA_nn t
  have hBt_nn : (0 : ℝ) ≤ B ^ (1 - t) := Real.rpow_nonneg hB_nn (1 - t)
  calc a ^ t * b ^ (1 - t)
      = ENNReal.ofReal A ^ t * ENNReal.ofReal B ^ (1 - t) := by rw [hofa, hofb]
    _ = ENNReal.ofReal (A ^ t) * ENNReal.ofReal (B ^ (1 - t)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hA_nn ht_pos.le,
            ENNReal.ofReal_rpow_of_nonneg hB_nn h1t_pos.le]
    _ = ENNReal.ofReal (A ^ t * B ^ (1 - t)) := by
        rw [← ENNReal.ofReal_mul hAt_nn]
    _ ≤ ENNReal.ofReal (t * A + (1 - t) * B) := ENNReal.ofReal_le_ofReal h_real
    _ = ENNReal.ofReal (t * A) + ENNReal.ofReal ((1 - t) * B) :=
        ENNReal.ofReal_add (mul_nonneg ht_pos.le hA_nn)
          (mul_nonneg h1t_pos.le hB_nn)
    _ = ENNReal.ofReal t * a + ENNReal.ofReal (1 - t) * b := by
        rw [ENNReal.ofReal_mul ht_pos.le, ENNReal.ofReal_mul h1t_pos.le,
            hofa, hofb]

/-- **Arithmetic-bound assembly (1D PL, ess-sup-aligned form).**

Under the PL pointwise hypothesis AND `essSup f = essSup g`:
$$t \cdot \int f \;+\; (1-t) \cdot \int g \;\le\; \int h.$$

The `essSup` alignment hypothesis is necessary for the pointwise level-measure
bound to apply at every `α`: for `α < essSup f = essSup g`, both level sets
have positive measure (hence non-empty); for `α ≥ essSup f = essSup g`, both
have null measure, so the LHS pointwise contribution is 0.

The unconditional `prekopaLeindler_1d` reduces to this conditional form by
rescaling `f → c•f, h → c^t•h` (with `c := essSup g / essSup f`) which
preserves both PL hypothesis and conclusion while equalizing ess-sups. -/
private theorem prekopaLeindler_1d_arithBound
    {f g h : ℝ → ℝ≥0∞}
    (hf_meas : Measurable f) (hg_meas : Measurable g) (hh_meas : Measurable h)
    {t : ℝ} (ht_pos : 0 < t) (ht_lt : t < 1)
    (h_le : ∀ x y : ℝ,
      f x ^ t * g y ^ (1 - t) ≤ h (t * x + (1 - t) * y))
    (h_ess_eq : essSup f volume = essSup g volume) :
    ENNReal.ofReal t * (∫⁻ x, f x) + ENNReal.ofReal (1 - t) * (∫⁻ y, g y)
      ≤ ∫⁻ z, h z := by
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt
  set M : ℝ≥0∞ := essSup f volume with hM_def
  -- Helper: for `β < M`, the level set `{φ > β}` has positive measure when
  -- `essSup φ = M`. Standard via `essSup_le_of_ae_le` contrapositive.
  have h_pos_meas : ∀ {φ : ℝ → ℝ≥0∞}, essSup φ volume = M →
      ∀ {β : ℝ≥0∞}, β < M → 0 < volume {x | β < φ x} := by
    intro φ hφ_ess β hβ
    by_contra h_neg
    rw [not_lt, nonpos_iff_eq_zero] at h_neg
    have h_ae : φ ≤ᵐ[volume] fun _ => β := by
      rw [Filter.EventuallyLE, MeasureTheory.ae_iff]
      simpa using h_neg
    have : essSup φ volume ≤ β := essSup_le_of_ae_le β h_ae
    rw [hφ_ess] at this
    exact absurd this (not_le.mpr hβ)
  -- Helper: for `β ≥ M`, the level set `{φ > β}` has null measure.
  have h_null_meas : ∀ {φ : ℝ → ℝ≥0∞}, essSup φ volume = M →
      ∀ {β : ℝ≥0∞}, M ≤ β → volume {x | β < φ x} = 0 := by
    intro φ hφ_ess β hβ
    have h_essSup_le : essSup φ volume ≤ β := hφ_ess.trans_le hβ
    -- {φ > β} ⊆ {φ > essSup φ}, latter null by `meas_essSup_lt`.
    have h_sub : {x | β < φ x} ⊆ {x | essSup φ volume < φ x} :=
      fun x hx => lt_of_le_of_lt h_essSup_le hx
    refine le_antisymm ?_ zero_le
    calc volume {x | β < φ x}
        ≤ volume {x | essSup φ volume < φ x} := MeasureTheory.measure_mono h_sub
      _ = 0 := meas_essSup_lt
  -- Named integrand functions (with explicit measurability):
  let volF : ℝ → ℝ≥0∞ := fun α => volume {x | ENNReal.ofReal α < f x}
  let volG : ℝ → ℝ≥0∞ := fun α => volume {y | ENNReal.ofReal α < g y}
  let volH : ℝ → ℝ≥0∞ := fun α => volume {z | ENNReal.ofReal α < h z}
  have hvolF_meas : Measurable volF :=
    measurable_measure_prodMk_left
      (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_fst)
        (hf_meas.comp measurable_snd))
  have hvolG_meas : Measurable volG :=
    measurable_measure_prodMk_left
      (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_fst)
        (hg_meas.comp measurable_snd))
  -- Pointwise bound on `volF, volG, volH`.
  have h_pointwise : ∀ α : ℝ, 0 < α →
      ENNReal.ofReal t * volF α + ENNReal.ofReal (1 - t) * volG α ≤ volH α := by
    intro α hα
    have hα_pos_e : (0 : ℝ≥0∞) < ENNReal.ofReal α :=
      ENNReal.ofReal_pos.mpr hα
    have hα_top : ENNReal.ofReal α ≠ ⊤ := ENNReal.ofReal_ne_top
    by_cases hαM : ENNReal.ofReal α < M
    · -- `α < M`: both level sets positive-measure ⇒ non-empty.
      have hA_pos : 0 < volume {x | ENNReal.ofReal α < f x} :=
        h_pos_meas hM_def.symm hαM
      have hB_pos : 0 < volume {y | ENNReal.ofReal α < g y} :=
        h_pos_meas (h_ess_eq.symm.trans hM_def.symm) hαM
      have hA_ne : ({x | ENNReal.ofReal α < f x} : Set ℝ).Nonempty :=
        MeasureTheory.nonempty_of_measure_ne_zero hA_pos.ne'
      have hB_ne : ({y | ENNReal.ofReal α < g y} : Set ℝ).Nonempty :=
        MeasureTheory.nonempty_of_measure_ne_zero hB_pos.ne'
      exact prekopaLeindler_1d_levelMeasureBound hf_meas hg_meas hh_meas
        ht_pos ht_lt h_le hα_pos_e hα_top hA_ne hB_ne
    · -- `α ≥ M`: both level sets null, LHS = 0.
      rw [not_lt] at hαM
      have hf_null : volF α = 0 := h_null_meas hM_def.symm hαM
      have hg_null : volG α = 0 := h_null_meas (h_ess_eq.symm.trans hM_def.symm) hαM
      change ENNReal.ofReal t * volF α + ENNReal.ofReal (1 - t) * volG α ≤ volH α
      rw [hf_null, hg_null, mul_zero, mul_zero, zero_add]
      exact zero_le
  -- Layer cake.
  rw [lintegral_eq_lintegral_meas_lt_ennreal hf_meas,
      lintegral_eq_lintegral_meas_lt_ennreal hg_meas,
      lintegral_eq_lintegral_meas_lt_ennreal hh_meas]
  -- Reshape to use volF/volG/volH names.
  change ENNReal.ofReal t * (∫⁻ α in Ioi (0:ℝ), volF α)
       + ENNReal.ofReal (1 - t) * (∫⁻ α in Ioi (0:ℝ), volG α)
       ≤ ∫⁻ α in Ioi (0:ℝ), volH α
  -- Pull constants inside.
  rw [← MeasureTheory.lintegral_const_mul _ hvolF_meas,
      ← MeasureTheory.lintegral_const_mul _ hvolG_meas]
  -- Combine sums.
  rw [← MeasureTheory.lintegral_add_left (hvolF_meas.const_mul _)]
  -- Apply pointwise bound.
  exact MeasureTheory.setLIntegral_mono'
    measurableSet_Ioi (fun α hα => h_pointwise α hα)

/-- **Prékopa-Leindler 1D — bounded-ess-sup helper.**

Same statement as `prekopaLeindler_1d` but with `essSup f, essSup g ≠ ⊤`.
Body: trivial 0-cases + main rescaling case. The unconditional
`prekopaLeindler_1d` reduces to this via truncation + monotone convergence. -/
private theorem prekopaLeindler_1d_essBdd
    {f g h : ℝ → ℝ≥0∞}
    (hf_meas : Measurable f) (hg_meas : Measurable g) (hh_meas : Measurable h)
    {t : ℝ} (ht_pos : 0 < t) (ht_lt : t < 1)
    (h_le : ∀ x y : ℝ,
      f x ^ t * g y ^ (1 - t) ≤ h (t * x + (1 - t) * y))
    (hMf_top : essSup f volume ≠ ⊤) (hMg_top : essSup g volume ≠ ⊤) :
    (∫⁻ x, f x) ^ t * (∫⁻ y, g y) ^ (1 - t) ≤ ∫⁻ z, h z := by
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt
  set Mf := essSup f volume with hMf_def
  set Mg := essSup g volume with hMg_def
  -- Trivial case `essSup f = 0` ⇒ `f = 0 a.e.` ⇒ `∫f = 0` ⇒ LHS = 0.
  by_cases hMf_zero : Mf = 0
  · have hf_int_zero : ∫⁻ x, f x = 0 := by
      rw [MeasureTheory.lintegral_eq_zero_iff hf_meas]
      filter_upwards [ENNReal.ae_le_essSup f] with x hx
      rw [← hMf_def, hMf_zero] at hx
      exact le_antisymm hx zero_le
    rw [hf_int_zero, ENNReal.zero_rpow_of_pos ht_pos, zero_mul]
    exact zero_le
  -- Symmetric: `essSup g = 0`.
  by_cases hMg_zero : Mg = 0
  · have hg_int_zero : ∫⁻ y, g y = 0 := by
      rw [MeasureTheory.lintegral_eq_zero_iff hg_meas]
      filter_upwards [ENNReal.ae_le_essSup g] with y hy
      rw [← hMg_def, hMg_zero] at hy
      exact le_antisymm hy zero_le
    rw [hg_int_zero, ENNReal.zero_rpow_of_pos h1t_pos, mul_zero]
    exact zero_le
  -- Main case: `Mf, Mg ∈ (0, ⊤)`. Rescale `f → c•f, h → c^t•h` with
  -- `c := Mg / Mf` (so `essSup (c•f) = c · Mf = Mg`).
  set c : ℝ≥0∞ := Mg / Mf with hc_def
  have hc_pos : (0 : ℝ≥0∞) < c := ENNReal.div_pos hMg_zero hMf_top
  have hc_top : c ≠ ⊤ := by
    rw [hc_def]
    exact (ENNReal.div_lt_top hMg_top hMf_zero).ne
  have hcMf_eq_Mg : c * Mf = Mg := by
    rw [hc_def, ENNReal.div_mul_cancel hMf_zero hMf_top]
  -- Define rescaled `f', h'`.
  set f' : ℝ → ℝ≥0∞ := fun x => c * f x with hf'_def
  set h' : ℝ → ℝ≥0∞ := fun z => c ^ t * h z with hh'_def
  have hf'_meas : Measurable f' := hf_meas.const_mul c
  have hh'_meas : Measurable h' := hh_meas.const_mul (c ^ t)
  -- `essSup f' = c * Mf = Mg = essSup g`.
  have hf'_essSup : essSup f' volume = Mg := by
    change essSup (fun x => c * f x) volume = Mg
    rw [ENNReal.essSup_const_mul, hcMf_eq_Mg]
  -- PL hypothesis for `(f', g, h')`.
  have h_le' : ∀ x y : ℝ,
      f' x ^ t * g y ^ (1 - t) ≤ h' (t * x + (1 - t) * y) := by
    intro x y
    change (c * f x) ^ t * g y ^ (1 - t) ≤ c ^ t * h (t * x + (1 - t) * y)
    rw [ENNReal.mul_rpow_of_nonneg _ _ ht_pos.le, mul_assoc]
    gcongr
    exact h_le x y
  -- Apply `arithBound` + AM-GM to `(f', g, h')`.
  have h_amgm := ennreal_geom_mean_le_arith_mean2_weighted ht_pos ht_lt
    (∫⁻ x, f' x) (∫⁻ y, g y)
  have h_arith := prekopaLeindler_1d_arithBound hf'_meas hg_meas hh'_meas
    ht_pos ht_lt h_le' (hf'_essSup.trans hMg_def.symm)
  have h_pl_rescaled :
      (∫⁻ x, f' x) ^ t * (∫⁻ y, g y) ^ (1 - t) ≤ ∫⁻ z, h' z :=
    le_trans h_amgm h_arith
  -- Translate: `∫f' = c · ∫f`, `∫h' = c^t · ∫h`. Cancel `c^t`.
  rw [show ∫⁻ x, f' x = c * ∫⁻ x, f x from
        MeasureTheory.lintegral_const_mul c hf_meas,
      show ∫⁻ z, h' z = c ^ t * ∫⁻ z, h z from
        MeasureTheory.lintegral_const_mul (c ^ t) hh_meas,
      ENNReal.mul_rpow_of_nonneg _ _ ht_pos.le, mul_assoc] at h_pl_rescaled
  -- Now `h_pl_rescaled : c^t * ((∫f)^t * (∫g)^(1-t)) ≤ c^t * ∫h`.
  have hct_ne_zero : c ^ t ≠ 0 := (ENNReal.rpow_pos hc_pos hc_top).ne'
  have hct_ne_top : c ^ t ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg ht_pos.le hc_top).ne
  -- `mul_le_mul_iff_left` gives the form `a * c ≤ b * c ↔ a ≤ b`. Convert via mul_comm.
  rw [mul_comm (c ^ t) _, mul_comm (c ^ t) _] at h_pl_rescaled
  exact (ENNReal.mul_le_mul_iff_left hct_ne_zero hct_ne_top).mp h_pl_rescaled

theorem prekopaLeindler_1d
    {f g h : ℝ → ℝ≥0∞}
    (hf_meas : Measurable f) (hg_meas : Measurable g) (hh_meas : Measurable h)
    {t : ℝ} (ht_pos : 0 < t) (ht_lt : t < 1)
    (h_le : ∀ x y : ℝ,
      f x ^ t * g y ^ (1 - t) ≤ h (t * x + (1 - t) * y)) :
    (∫⁻ x, f x) ^ t * (∫⁻ y, g y) ^ (1 - t) ≤ ∫⁻ z, h z := by
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt
  -- Truncate `f, g`: `f_n := f ⊓ n, g_n := g ⊓ n`. Both `essSup ≤ n < ⊤`.
  set fN : ℕ → ℝ → ℝ≥0∞ := fun n x => f x ⊓ (n : ℝ≥0∞) with hfN_def
  set gN : ℕ → ℝ → ℝ≥0∞ := fun n y => g y ⊓ (n : ℝ≥0∞) with hgN_def
  have hfN_meas : ∀ n, Measurable (fN n) := fun n => hf_meas.inf measurable_const
  have hgN_meas : ∀ n, Measurable (gN n) := fun n => hg_meas.inf measurable_const
  have hfN_essSup_top : ∀ n, essSup (fN n) volume ≠ ⊤ := fun n => by
    have h_le_n : essSup (fN n) volume ≤ (n : ℝ≥0∞) :=
      essSup_le_of_ae_le _ (Filter.Eventually.of_forall fun _ => inf_le_right)
    exact ne_of_lt (lt_of_le_of_lt h_le_n ENNReal.coe_lt_top)
  have hgN_essSup_top : ∀ n, essSup (gN n) volume ≠ ⊤ := fun n => by
    have h_le_n : essSup (gN n) volume ≤ (n : ℝ≥0∞) :=
      essSup_le_of_ae_le _ (Filter.Eventually.of_forall fun _ => inf_le_right)
    exact ne_of_lt (lt_of_le_of_lt h_le_n ENNReal.coe_lt_top)
  -- PL hypothesis for `(fN n, gN m, h)` (any n, m): truncation only weakens.
  have h_le_N : ∀ n m, ∀ x y : ℝ,
      fN n x ^ t * gN m y ^ (1 - t) ≤ h (t * x + (1 - t) * y) := by
    intro n m x y
    calc fN n x ^ t * gN m y ^ (1 - t)
        ≤ f x ^ t * g y ^ (1 - t) := by
          gcongr <;> exact inf_le_left
      _ ≤ h (t * x + (1 - t) * y) := h_le x y
  -- Per-(n, m): apply bdd helper.
  have h_per_nm : ∀ n m,
      (∫⁻ x, fN n x) ^ t * (∫⁻ y, gN m y) ^ (1 - t) ≤ ∫⁻ z, h z := fun n m =>
    prekopaLeindler_1d_essBdd (hfN_meas n) (hgN_meas m) hh_meas ht_pos ht_lt
      (h_le_N n m) (hfN_essSup_top n) (hgN_essSup_top m)
  -- Monotone in n: `∫fN n ↑ ∫f` (MCT). Similarly gN.
  have hfN_mono : Monotone fun n => ∫⁻ x, fN n x := by
    intro n m hnm
    apply MeasureTheory.lintegral_mono
    intro x; exact inf_le_inf_left _ (by exact_mod_cast hnm)
  have hgN_mono : Monotone fun m => ∫⁻ y, gN m y := by
    intro n m hnm
    apply MeasureTheory.lintegral_mono
    intro y; exact inf_le_inf_left _ (by exact_mod_cast hnm)
  have hfN_iSup : ⨆ n, ∫⁻ x, fN n x = ∫⁻ x, f x := by
    rw [← MeasureTheory.lintegral_iSup hfN_meas (fun n m hnm x =>
      inf_le_inf_left _ (by exact_mod_cast hnm))]
    apply MeasureTheory.lintegral_congr
    intro x
    simp only [fN]
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  have hgN_iSup : ⨆ m, ∫⁻ y, gN m y = ∫⁻ y, g y := by
    rw [← MeasureTheory.lintegral_iSup hgN_meas (fun n m hnm y =>
      inf_le_inf_left _ (by exact_mod_cast hnm))]
    apply MeasureTheory.lintegral_congr
    intro y
    simp only [gN]
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  -- Conclude: `(∫f)^t * (∫g)^(1-t) ≤ ∫h` via iSup commute with rpow + mul.
  -- `(∫f)^t = (⨆ n, ∫fN n)^t = ⨆ n, (∫fN n)^t` (rpow continuous + monotone).
  -- Similarly for g.
  -- `(⨆ n, A_n) * (⨆ m, B_m) = ⨆ n, ⨆ m, A_n * B_m ≤ ⨆ k, A_k * B_k ≤ ∫h`.
  -- Helper: `(⨆ a_n)^p = ⨆ a_n^p` for monotone `a_n` and `p ≥ 0`.
  -- Via `tendsto_atTop_iSup` + `continuous_rpow_const` + `tendsto_nhds_unique`.
  have h_rpow_iSup : ∀ (a : ℕ → ℝ≥0∞) (p : ℝ), 0 ≤ p → Monotone a →
      (⨆ n, a n) ^ p = ⨆ n, a n ^ p := by
    intro a p hp ha_mono
    have h_tendsto : Filter.Tendsto a Filter.atTop (𝓝 (⨆ n, a n)) :=
      tendsto_atTop_iSup ha_mono
    have h_tendsto_pow : Filter.Tendsto (fun n => a n ^ p) Filter.atTop
        (𝓝 ((⨆ n, a n) ^ p)) :=
      (ENNReal.continuous_rpow_const.tendsto _).comp h_tendsto
    have ha_pow_mono : Monotone (fun n => a n ^ p) := fun n m hnm =>
      ENNReal.rpow_le_rpow (ha_mono hnm) hp
    exact tendsto_nhds_unique h_tendsto_pow (tendsto_atTop_iSup ha_pow_mono)
  rw [← hfN_iSup, ← hgN_iSup]
  -- Push rpow inside iSup.
  rw [h_rpow_iSup _ t ht_pos.le hfN_mono,
      h_rpow_iSup _ (1 - t) h1t_pos.le hgN_mono]
  -- `(⨆ n, A_n) * (⨆ m, B_m) = ⨆ n, ⨆ m, A_n * B_m`.
  rw [ENNReal.iSup_mul]
  refine iSup_le fun n => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun m => ?_
  -- Goal: `(∫fN n)^t * (∫gN m)^(1-t) ≤ ∫h`. Use `h_per_nm n m`.
  exact h_per_nm n m

/-- **Prékopa-Leindler inequality (finite-dimensional form).**

For nonneg measurable `f, g, h : (ι → ℝ) → ℝ≥0∞` (with `ι` finite) and
`t ∈ (0, 1)` such that
$h(t \cdot x + (1-t) \cdot y) \ge f(x)^t \cdot g(y)^{1-t}$
for all `x, y : ι → ℝ`, we have
$$\int h \;\ge\; \left(\int f\right)^t \cdot \left(\int g\right)^{1-t}$$
where all integrals are with respect to the Pi product Lebesgue measure on
`ι → ℝ` (available as `volume` via `MeasureTheory.MeasureSpace.pi`).

The statement uses `ι → ℝ` rather than `EuclideanSpace ℝ ι` because only the
former has a default `MeasureSpace` instance (by Mathlib design — `PiLp` is a
type synonym chosen *not* to inherit the Pi measure to avoid ambiguity with
Haar measure). For the `anderson_lemma_set` application, transfer via
`PiLp.volume_preserving_toLp` / `EuclideanSpace.equiv`.

**Proof sketch (deferred)**: induction on `Fintype.card ι`.
* Base (`card ι = 0`): `ι → ℝ` is a singleton (`dirac`), both sides reduce to
  evaluation at the unique point; the PL hypothesis at that point is the
  conclusion.
* Step: pick an element `i : ι` (possible since induction is on cardinality),
  split `(ι → ℝ) ≃ᵐ ℝ × ((ι \ {i}) → ℝ)` via `MeasurableEquiv.piSplitAt` or
  `MeasurableEquiv.piFinSuccAbove`. By Fubini, rewrite each integral as a
  double integral: outer over the `i`-th coordinate, inner over the remaining
  `card ι - 1` coordinates. Apply the inductive (smaller-dim) PL to the
  inner integrals fibre-wise (for fixed first-coordinate values `(u, v)`, the
  functions `f(u, ·), g(v, ·), h((tu + (1-t)v), ·)` satisfy the PL hypothesis
  with parameter `t`); the marginalised integrals are log-concave in the
  outer variable by exactly this inductive step. Close with 1D PL on the outer
  variable.

This is the form directly consumed by `anderson_lemma_set` in
`ForMathlib/Anderson.lean`: apply with `f(x) := ρ(x) · 𝟙_{C-y}(x)`,
`g(x) := ρ(x) · 𝟙_{C+y}(x)`, `h(x) := ρ(x) · 𝟙_C(x)` (where `ρ` is the
Gaussian density, in `(ι → ℝ)`-coordinates) and `t = 1/2`; the pointwise
hypothesis follows from log-concavity of `ρ` and midpoint-convexity of `C`. -/
theorem prekopaLeindler.{u}
    {ι : Type u} [Fintype ι]
    {f g h : (ι → ℝ) → ℝ≥0∞}
    (hf_meas : Measurable f) (hg_meas : Measurable g) (hh_meas : Measurable h)
    {t : ℝ} (ht_pos : 0 < t) (ht_lt : t < 1)
    (h_le : ∀ x y : ι → ℝ,
      f x ^ t * g y ^ (1 - t) ≤ h (t • x + (1 - t) • y)) :
    (∫⁻ x, f x) ^ t * (∫⁻ y, g y) ^ (1 - t) ≤ ∫⁻ z, h z := by
  -- Generalise over the index type κ and over `(f, g, h, s)` so we can run
  -- `Fintype.induction_empty_option` (the predicate must be `(κ : Type u) →
  -- [Fintype κ] → Prop`, sharing the universe of `ι`).
  suffices H : ∀ (κ : Type u) [Fintype κ] (f g h : (κ → ℝ) → ℝ≥0∞),
      Measurable f → Measurable g → Measurable h →
      ∀ {s : ℝ}, 0 < s → s < 1 →
      (∀ x y : κ → ℝ, f x ^ s * g y ^ (1 - s) ≤ h (s • x + (1 - s) • y)) →
      (∫⁻ x, f x) ^ s * (∫⁻ y, g y) ^ (1 - s) ≤ ∫⁻ z, h z by
    exact H ι f g h hf_meas hg_meas hh_meas ht_pos ht_lt h_le
  intro κ _Fκ
  refine Fintype.induction_empty_option
    (P := fun κ [Fintype κ] => ∀ (f g h : (κ → ℝ) → ℝ≥0∞),
      Measurable f → Measurable g → Measurable h →
      ∀ {s : ℝ}, 0 < s → s < 1 →
      (∀ x y : κ → ℝ, f x ^ s * g y ^ (1 - s) ≤ h (s • x + (1 - s) • y)) →
      (∫⁻ x, f x) ^ s * (∫⁻ y, g y) ^ (1 - s) ≤ ∫⁻ z, h z) ?_ ?_ ?_ κ
  · -- `of_equiv`: transport along an `Equiv α ≃ β`. Pull `(f, g, h)` back
    -- through `(piCongrLeft (fun _ : α => ℝ) e.symm).symm : (α → ℝ) ≃ᵐ (β → ℝ)`,
    -- whose value `ψ.symm x b = x (e.symm b)` is `rfl`-apply.
    intro α β _Fβ e IH f g h hf hg hh s hs hs1 hle
    letI : Fintype α := Fintype.ofEquiv β e.symm
    set ψ : (β → ℝ) ≃ᵐ (α → ℝ) :=
      MeasurableEquiv.piCongrLeft (fun _ : α => ℝ) e.symm with hψ_def
    -- `ψ.symm` preserves affine combinations (componentwise).
    have hψ_smul : ∀ x y : α → ℝ,
        ψ.symm (s • x + (1 - s) • y) = s • ψ.symm x + (1 - s) • ψ.symm y := fun _ _ => rfl
    -- Volume transfer: `(volume_α).map ψ.symm = volume_β`.
    have h_vol_fwd : (volume : Measure (β → ℝ)).map ψ = (volume : Measure (α → ℝ)) := by
      conv_lhs => rw [MeasureTheory.volume_pi]
      conv_rhs => rw [MeasureTheory.volume_pi]
      exact MeasureTheory.Measure.pi_map_piCongrLeft e.symm (fun _ : α => volume)
    have h_vol : (volume : Measure (α → ℝ)).map ψ.symm = (volume : Measure (β → ℝ)) := by
      rw [← h_vol_fwd, MeasurableEquiv.map_symm_map]
    -- Pull `(f, g, h)` back to `(α → ℝ)`.
    have hf' : Measurable (f ∘ ψ.symm) := hf.comp ψ.symm.measurable
    have hg' : Measurable (g ∘ ψ.symm) := hg.comp ψ.symm.measurable
    have hh' : Measurable (h ∘ ψ.symm) := hh.comp ψ.symm.measurable
    have hle' : ∀ x y : α → ℝ,
        (f ∘ ψ.symm) x ^ s * (g ∘ ψ.symm) y ^ (1 - s)
        ≤ (h ∘ ψ.symm) (s • x + (1 - s) • y) := by
      intro x y
      change f (ψ.symm x) ^ s * g (ψ.symm y) ^ (1 - s) ≤ h (ψ.symm (s • x + (1 - s) • y))
      rw [hψ_smul x y]
      exact hle (ψ.symm x) (ψ.symm y)
    -- Translate β-side integrals back to α-side via `lintegral_map`.
    have hf_int : ∫⁻ y, f y = ∫⁻ x, f (ψ.symm x) := by
      conv_lhs => rw [show (volume : Measure (β → ℝ))
          = (volume : Measure (α → ℝ)).map ψ.symm from h_vol.symm]
      exact MeasureTheory.lintegral_map hf ψ.symm.measurable
    have hg_int : ∫⁻ y, g y = ∫⁻ x, g (ψ.symm x) := by
      conv_lhs => rw [show (volume : Measure (β → ℝ))
          = (volume : Measure (α → ℝ)).map ψ.symm from h_vol.symm]
      exact MeasureTheory.lintegral_map hg ψ.symm.measurable
    have hh_int : ∫⁻ y, h y = ∫⁻ x, h (ψ.symm x) := by
      conv_lhs => rw [show (volume : Measure (β → ℝ))
          = (volume : Measure (α → ℝ)).map ψ.symm from h_vol.symm]
      exact MeasureTheory.lintegral_map hh ψ.symm.measurable
    rw [hf_int, hg_int, hh_int]
    exact IH (f ∘ ψ.symm) (g ∘ ψ.symm) (h ∘ ψ.symm) hf' hg' hh' hs hs1 hle'
  · -- `h_empty`: `PEmpty → ℝ` is a singleton. Volume is Dirac at the unique
    -- point; all integrals reduce to evaluation, the conclusion is the PL
    -- hypothesis at that point.
    intro f g h hf_meas hg_meas hh_meas s hs_pos hs_lt h_le
    have h_volume : (volume : Measure (PEmpty → ℝ))
        = Measure.dirac (fun a : PEmpty => isEmptyElim a) :=
      Measure.volume_pi_eq_dirac _
    rw [h_volume, lintegral_dirac' _ hf_meas, lintegral_dirac' _ hg_meas,
        lintegral_dirac' _ hh_meas]
    have h_pl := h_le (fun a => isEmptyElim a) (fun a => isEmptyElim a)
    have h_smul : s • (fun a : PEmpty => isEmptyElim a : PEmpty → ℝ)
                  + (1 - s) • (fun a : PEmpty => isEmptyElim a : PEmpty → ℝ)
                = (fun a : PEmpty => isEmptyElim a : PEmpty → ℝ) := by
      funext a; exact isEmptyElim a
    rwa [h_smul] at h_pl
  · -- `h_option`: `P α ⇒ P (Option α)`. Split the index off the `none`-coord
    -- via `MeasurableEquiv.piOptionEquivProd`, push integrals through Fubini
    -- to land outer-on-ℝ + inner-on-(α → ℝ); apply IH fibrewise to obtain the
    -- 1D PL hypothesis on the marginalised integrals; close with
    -- `prekopaLeindler_1d`.
    intro α _Fα IH f g h hf hg hh s hs hs1 hle
    let E : ((i : Option α) → ℝ) ≃ᵐ ((i : α) → ℝ) × ℝ :=
      MeasurableEquiv.piOptionEquivProd (fun _ : Option α => ℝ)
    -- `E.symm` is `rfl`-apply at `none` (gives `u`) and `some a` (gives `x' a`).
    have hE_none : ∀ (x' : α → ℝ) (u : ℝ),
        E.symm (x', u) none = u := fun _ _ => rfl
    have hE_some : ∀ (x' : α → ℝ) (u : ℝ) (a : α),
        E.symm (x', u) (some a) = x' a := fun _ _ _ => rfl
    -- `E.symm` preserves affine combinations (verified at each `Option` case).
    have hE_smul : ∀ (x' y' : α → ℝ) (u v : ℝ),
        s • E.symm (x', u) + (1 - s) • E.symm (y', v)
        = E.symm (s • x' + (1 - s) • y', s * u + (1 - s) * v) := by
      intro x' y' u v
      funext i
      cases i with
      | none =>
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        change s * u + (1 - s) * v = s * u + (1 - s) * v
        rfl
      | some a =>
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        change s * x' a + (1 - s) * y' a = s * x' a + (1 - s) * y' a
        rfl
    -- Volume transfer: `(volume_α.prod volume_ℝ).map E.symm = volume_OptionAlpha`.
    have h_vol : ((volume : Measure (α → ℝ)).prod (volume : Measure ℝ)).map E.symm
        = (volume : Measure (Option α → ℝ)) := by
      conv_rhs => rw [MeasureTheory.volume_pi]
      conv_lhs => rw [show (volume : Measure (α → ℝ))
          = MeasureTheory.Measure.pi (fun _ : α => volume) from MeasureTheory.volume_pi]
      exact MeasureTheory.Measure.pi_map_piOptionEquivProd
        (fun _ : Option α => volume)
    -- Marginalised functions on ℝ.
    set F : ℝ → ℝ≥0∞ := fun u => ∫⁻ x' : α → ℝ, f (E.symm (x', u)) with hF_def
    set G : ℝ → ℝ≥0∞ := fun v => ∫⁻ y' : α → ℝ, g (E.symm (y', v)) with hG_def
    set H_marg : ℝ → ℝ≥0∞ := fun w => ∫⁻ z' : α → ℝ, h (E.symm (z', w)) with hH_def
    -- Measurability of `f ∘ E.symm`, `g ∘ E.symm`, `h ∘ E.symm`.
    have hf_comp : Measurable (fun p : (α → ℝ) × ℝ => f (E.symm p)) :=
      hf.comp E.symm.measurable
    have hg_comp : Measurable (fun p : (α → ℝ) × ℝ => g (E.symm p)) :=
      hg.comp E.symm.measurable
    have hh_comp : Measurable (fun p : (α → ℝ) × ℝ => h (E.symm p)) :=
      hh.comp E.symm.measurable
    have hF_meas : Measurable F := Measurable.lintegral_prod_left' hf_comp
    have hG_meas : Measurable G := Measurable.lintegral_prod_left' hg_comp
    have hH_marg_meas : Measurable H_marg := Measurable.lintegral_prod_left' hh_comp
    -- 1D PL hypothesis on `(F, G, H_marg)` via IH at each `(u, v) ∈ ℝ × ℝ`.
    have h_FGH_le : ∀ u v : ℝ,
        F u ^ s * G v ^ (1 - s) ≤ H_marg (s * u + (1 - s) * v) := by
      intro u v
      have hf_slice : Measurable (fun x' : α → ℝ => f (E.symm (x', u))) :=
        hf.comp (E.symm.measurable.comp (measurable_id.prodMk measurable_const))
      have hg_slice : Measurable (fun y' : α → ℝ => g (E.symm (y', v))) :=
        hg.comp (E.symm.measurable.comp (measurable_id.prodMk measurable_const))
      have hh_slice : Measurable (fun z' : α → ℝ =>
          h (E.symm (z', s * u + (1 - s) * v))) :=
        hh.comp (E.symm.measurable.comp (measurable_id.prodMk measurable_const))
      have h_slice_le : ∀ x' y' : α → ℝ,
          f (E.symm (x', u)) ^ s * g (E.symm (y', v)) ^ (1 - s)
          ≤ h (E.symm (s • x' + (1 - s) • y', s * u + (1 - s) * v)) := by
        intro x' y'
        have h_pl := hle (E.symm (x', u)) (E.symm (y', v))
        rw [hE_smul] at h_pl
        exact h_pl
      exact IH _ _ _ hf_slice hg_slice hh_slice hs hs1 h_slice_le
    -- Apply 1D PL.
    have h_1d := prekopaLeindler_1d hF_meas hG_meas hH_marg_meas hs hs1 h_FGH_le
    -- Translate full Option-α integrals back via `h_vol` + Fubini.
    have h_int_split : ∀ (k : (Option α → ℝ) → ℝ≥0∞), Measurable k →
        ∫⁻ z, k z = ∫⁻ u : ℝ, ∫⁻ x' : α → ℝ, k (E.symm (x', u)) := by
      intro k hk
      conv_lhs => rw [show (volume : Measure (Option α → ℝ))
          = ((volume : Measure (α → ℝ)).prod (volume : Measure ℝ)).map E.symm
        from h_vol.symm]
      rw [MeasureTheory.lintegral_map hk E.symm.measurable]
      exact MeasureTheory.lintegral_prod_symm' _ (hk.comp E.symm.measurable)
    rw [h_int_split f hf, h_int_split g hg, h_int_split h hh]
    exact h_1d

end AsymptoticStatistics

end WeakSimplex.Vendor.StatLean


end


-- ===== module Solutions.WSC.LogConcavity.Prekopa =====
section

/-!
# Prékopa marginalization

This module wraps the attributed StatLean Prékopa--Leindler theorem and exposes the exact
log-concave marginalization and convolution interfaces used downstream.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace WeakSimplex

universe u v

/-- Project wrapper around the attributed finite-dimensional Prékopa--Leindler theorem. -/
theorem prekopa_leindler
    {ι : Type u} [Fintype ι]
    {f g h : (ι → ℝ) → ℝ≥0∞}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hh_meas : Measurable h)
    {t : ℝ} (ht_pos : 0 < t) (ht_lt : t < 1)
    (h_le : ∀ x y,
      f x ^ t * g y ^ (1 - t) ≤ h (t • x + (1 - t) • y)) :
    (∫⁻ x, f x) ^ t * (∫⁻ y, g y) ^ (1 - t) ≤ ∫⁻ z, h z :=
  Vendor.StatLean.AsymptoticStatistics.prekopaLeindler
    hf_meas hg_meas hh_meas ht_pos ht_lt h_le

/-- Integrating out finite-dimensional Euclidean coordinates preserves log-concavity. -/
theorem isLogConcave_lintegral_right
    {E : Type u} {ι : Type v}
    [AddCommMonoid E] [Module ℝ E] [Fintype ι]
    {F : E → (ι → ℝ) → ℝ≥0∞}
    (hF_meas : ∀ x, Measurable (F x))
    (hF_lc : IsLogConcave (fun p : E × (ι → ℝ) ↦ F p.1 p.2)) :
    IsLogConcave (fun x ↦ ∫⁻ y, F x y) := by
  intro t ht_pos ht_lt x y
  exact prekopa_leindler (f := F x) (g := F y)
    (h := F (t • x + (1 - t) • y))
    (hF_meas x) (hF_meas y) (hF_meas (t • x + (1 - t) • y))
    ht_pos ht_lt fun a b ↦ by
      simpa using hF_lc ht_pos ht_lt (x, a) (y, b)

/-- Measurable log-concave marginalization, including the measurability needed for iteration. -/
theorem measurable_isLogConcave_lintegral_right
    {E : Type u} {ι : Type v}
    [MeasurableSpace E] [AddCommMonoid E] [Module ℝ E] [Fintype ι]
    {F : E → (ι → ℝ) → ℝ≥0∞}
    (hF_meas : Measurable (Function.uncurry F))
    (hF_lc : IsLogConcave (fun p : E × (ι → ℝ) ↦ F p.1 p.2)) :
    Measurable (fun x ↦ ∫⁻ y, F x y) ∧
      IsLogConcave (fun x ↦ ∫⁻ y, F x y) := by
  refine ⟨hF_meas.lintegral_prod_right, isLogConcave_lintegral_right ?_ hF_lc⟩
  intro x
  exact hF_meas.comp (measurable_const.prodMk measurable_id)

/-- Convolution preserves measurable log-concavity in finite-dimensional coordinates. -/
theorem measurable_isLogConcave_convolution
    {ι : Type v} [Fintype ι]
    {f g : (ι → ℝ) → ℝ≥0∞}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_lc : IsLogConcave f) (hg_lc : IsLogConcave g) :
    Measurable (fun x ↦ ∫⁻ y, f (x - y) * g y) ∧
      IsLogConcave (fun x ↦ ∫⁻ y, f (x - y) * g y) := by
  let F : (ι → ℝ) → (ι → ℝ) → ℝ≥0∞ := fun x y ↦ f (x - y) * g y
  have hF_meas : Measurable (Function.uncurry F) :=
    (hf_meas.comp (measurable_fst.sub measurable_snd)).mul
      (hg_meas.comp measurable_snd)
  have hF_lc : IsLogConcave (fun p : (ι → ℝ) × (ι → ℝ) ↦ F p.1 p.2) := by
    intro t ht_pos ht_lt p q
    change (f (p.1 - p.2) * g p.2) ^ t *
      (f (q.1 - q.2) * g q.2) ^ (1 - t) ≤ _
    rw [ENNReal.mul_rpow_of_nonneg _ _ ht_pos.le,
      ENNReal.mul_rpow_of_nonneg _ _ (sub_nonneg.mpr ht_lt.le)]
    calc
      (f (p.1 - p.2) ^ t * g p.2 ^ t) *
          (f (q.1 - q.2) ^ (1 - t) * g q.2 ^ (1 - t)) =
        (f (p.1 - p.2) ^ t * f (q.1 - q.2) ^ (1 - t)) *
          (g p.2 ^ t * g q.2 ^ (1 - t)) := by
            ac_rfl
      _ ≤ f (t • (p.1 - p.2) + (1 - t) • (q.1 - q.2)) *
          g (t • p.2 + (1 - t) • q.2) :=
        mul_le_mul (hf_lc ht_pos ht_lt _ _) (hg_lc ht_pos ht_lt _ _) bot_le bot_le
      _ = F ((t • p + (1 - t) • q).1) ((t • p + (1 - t) • q).2) := by
        congr 1
        congr 1
        funext i
        change t * (p.1 i - p.2 i) + (1 - t) * (q.1 i - q.2 i) =
          (t * p.1 i + (1 - t) * q.1 i) -
            (t * p.2 i + (1 - t) * q.2 i)
        ring
  simpa only [F] using measurable_isLogConcave_lintegral_right hF_meas hF_lc

end WeakSimplex

end
end


-- ===== module Solutions.WSC.Product.NormalizedSelfConvolution =====
section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace WeakSimplex

private def normalizedSelfConvolutionENNReal (h : ℝ → ℝ≥0∞) (u : ℝ) : ℝ≥0∞ :=
  ∫⁻ v, h ((u + v) / Real.sqrt 2) * h ((u - v) / Real.sqrt 2) ∂gaussianReal 0 1

/-- The density-coordinate normalized self-convolution relative to standard Gaussian measure.

This total `toReal` wrapper is used under boundedness in the substantive interface theorems. -/
def normalizedSelfConvolution (h : ℝ → ℝ) (u : ℝ) : ℝ :=
  (normalizedSelfConvolutionENNReal (fun x ↦ ENNReal.ofReal (h x)) u).toReal

private theorem measurable_normalizedSelfConvolutionENNReal
    {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    Measurable (normalizedSelfConvolutionENNReal h) := by
  apply Measurable.lintegral_prod_right
  exact (hh.comp ((measurable_fst.add measurable_snd).div_const _)).mul
    (hh.comp ((measurable_fst.sub measurable_snd).div_const _))

private theorem normalizedSelfConvolutionENNReal_le
    {h : ℝ → ℝ≥0∞} {C : ℝ≥0∞} (hh : ∀ x, h x ≤ C) (u : ℝ) :
    normalizedSelfConvolutionENNReal h u ≤ C ^ 2 := by
  calc
    normalizedSelfConvolutionENNReal h u ≤ ∫⁻ _ : ℝ, C ^ 2 ∂gaussianReal 0 1 := by
      apply lintegral_mono
      intro v
      simpa [pow_two] using mul_le_mul (hh _) (hh _) bot_le bot_le
    _ = C ^ 2 := by simp

private def gaussianKernelOne_NormalizedSelfConvolution (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(x ^ 2) / 2))

private theorem isLogConcave_gaussianKernelOne_NormalizedSelfConvolution : IsLogConcave gaussianKernelOne_NormalizedSelfConvolution := by
  intro t ht_pos ht_lt x y
  rw [gaussianKernelOne_NormalizedSelfConvolution, gaussianKernelOne_NormalizedSelfConvolution, gaussianKernelOne_NormalizedSelfConvolution,
    ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
    ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.exp_pos _).le _),
    ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  simp only [smul_eq_mul]
  have hrem : 0 ≤ t * (1 - t) * (x - y) ^ 2 :=
    mul_nonneg (mul_nonneg ht_pos.le (sub_nonneg.mpr ht_lt.le)) (sq_nonneg _)
  nlinarith

private theorem gaussianPDF_zero_one_eq_const_mul_kernel_NormalizedSelfConvolution (x : ℝ) :
    gaussianPDF 0 1 x =
      ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ * gaussianKernelOne_NormalizedSelfConvolution x := by
  rw [gaussianPDF, gaussianPDFReal_def, gaussianKernelOne_NormalizedSelfConvolution]
  norm_num

private theorem isLogConcave_gaussianPDF_zero_one_NormalizedSelfConvolution : IsLogConcave (gaussianPDF 0 1) := by
  have hEq : gaussianPDF 0 1 = fun x ↦
      ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ * gaussianKernelOne_NormalizedSelfConvolution x := by
    funext x
    exact gaussianPDF_zero_one_eq_const_mul_kernel_NormalizedSelfConvolution x
  rw [hEq]
  change IsLogConcave
    ((fun _ : ℝ ↦ ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹) * gaussianKernelOne_NormalizedSelfConvolution)
  exact (isLogConcave_const (E := ℝ)
    (ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹)).mul isLogConcave_gaussianKernelOne_NormalizedSelfConvolution

private theorem isLogConcave_comp_sumDivSqrtTwo
    {h : ℝ → ℝ≥0∞} (hh : IsLogConcave h) :
    IsLogConcave (fun p : ℝ × ℝ ↦ h ((p.1 + p.2) / Real.sqrt 2)) := by
  intro t ht_pos ht_lt p q
  have hmain := hh ht_pos ht_lt ((p.1 + p.2) / Real.sqrt 2)
    ((q.1 + q.2) / Real.sqrt 2)
  convert hmain using 1
  change h _ = h _
  congr 1
  change (t * p.1 + (1 - t) * q.1 + (t * p.2 + (1 - t) * q.2)) /
      Real.sqrt 2 =
    t * ((p.1 + p.2) / Real.sqrt 2) +
      (1 - t) * ((q.1 + q.2) / Real.sqrt 2)
  ring

private theorem isLogConcave_comp_subDivSqrtTwo
    {h : ℝ → ℝ≥0∞} (hh : IsLogConcave h) :
    IsLogConcave (fun p : ℝ × ℝ ↦ h ((p.1 - p.2) / Real.sqrt 2)) := by
  intro t ht_pos ht_lt p q
  have hmain := hh ht_pos ht_lt ((p.1 - p.2) / Real.sqrt 2)
    ((q.1 - q.2) / Real.sqrt 2)
  convert hmain using 1
  change h _ = h _
  congr 1
  change (t * p.1 + (1 - t) * q.1 - (t * p.2 + (1 - t) * q.2)) /
      Real.sqrt 2 =
    t * ((p.1 - p.2) / Real.sqrt 2) +
      (1 - t) * ((q.1 - q.2) / Real.sqrt 2)
  ring

private theorem isLogConcave_lintegral_real_right
    {E : Type*} [MeasurableSpace E] [AddCommMonoid E] [Module ℝ E]
    {F : E → ℝ → ℝ≥0∞}
    (hF_meas : Measurable (Function.uncurry F))
    (hF_lc : IsLogConcave (fun p : E × ℝ ↦ F p.1 p.2)) :
    IsLogConcave (fun x ↦ ∫⁻ y, F x y) := by
  let G : E → (Fin 1 → ℝ) → ℝ≥0∞ := fun x y ↦
    F x (MeasurableEquiv.funUnique (Fin 1) ℝ y)
  have hG_meas : ∀ x, Measurable (G x) := fun x ↦
    (hF_meas.comp (measurable_const.prodMk
      (MeasurableEquiv.funUnique (Fin 1) ℝ).measurable))
  have hG_lc : IsLogConcave (fun p : E × (Fin 1 → ℝ) ↦ G p.1 p.2) := by
    intro t ht_pos ht_lt p q
    simpa [G, MeasurableEquiv.funUnique, MeasurableEquiv.piUnique,
      Equiv.funUnique, Equiv.piUnique] using
        hF_lc ht_pos ht_lt
          (p.1, MeasurableEquiv.funUnique (Fin 1) ℝ p.2)
          (q.1, MeasurableEquiv.funUnique (Fin 1) ℝ q.2)
  have hmain := isLogConcave_lintegral_right hG_meas hG_lc
  have hEq : (fun x ↦ ∫⁻ y, G x y) = fun x ↦ ∫⁻ y, F x y := by
    funext x
    exact (volume_preserving_funUnique (Fin 1) ℝ).lintegral_comp_emb
      (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding (F x)
  rwa [hEq] at hmain

private theorem isLogConcave_normalizedSelfConvolutionENNReal
    {h : ℝ → ℝ≥0∞} (hh_meas : Measurable h) (hh_lc : IsLogConcave h) :
    IsLogConcave (normalizedSelfConvolutionENNReal h) := by
  let F : ℝ → ℝ → ℝ≥0∞ := fun u v ↦
    h ((u + v) / Real.sqrt 2) * h ((u - v) / Real.sqrt 2) * gaussianPDF 0 1 v
  have hF_meas : Measurable (Function.uncurry F) :=
    (((hh_meas.comp ((measurable_fst.add measurable_snd).div_const _)).mul
      (hh_meas.comp ((measurable_fst.sub measurable_snd).div_const _))).mul
        ((measurable_gaussianPDF 0 1).comp measurable_snd))
  have hF_lc : IsLogConcave (fun p : ℝ × ℝ ↦ F p.1 p.2) :=
    ((isLogConcave_comp_sumDivSqrtTwo hh_lc).mul
      (isLogConcave_comp_subDivSqrtTwo hh_lc)).mul
        (isLogConcave_gaussianPDF_zero_one_NormalizedSelfConvolution.comp_affineMap
          (ContinuousLinearMap.snd ℝ ℝ ℝ).toLinearMap.toAffineMap)
  have hMarg := isLogConcave_lintegral_real_right hF_meas hF_lc
  have hEq : normalizedSelfConvolutionENNReal h = fun u ↦ ∫⁻ v, F u v := by
    funext u
    rw [normalizedSelfConvolutionENNReal, gaussianReal_of_var_ne_zero 0 one_ne_zero,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1)]
    · apply lintegral_congr
      intro v
      simp only [Pi.mul_apply, F]
      ac_rfl
    · exact ((hh_meas.comp ((measurable_const.add measurable_id).div_const _)).mul
        (hh_meas.comp ((measurable_const.sub measurable_id).div_const _)))
  rwa [hEq]

theorem measurable_normalizedSelfConvolution
    {h : ℝ → ℝ} (hh : Measurable h) :
    Measurable (normalizedSelfConvolution h) := by
  exact (measurable_normalizedSelfConvolutionENNReal hh.ennreal_ofReal).ennreal_toReal

theorem normalizedSelfConvolution_nonneg (h : ℝ → ℝ) (u : ℝ) :
    0 ≤ normalizedSelfConvolution h u :=
  ENNReal.toReal_nonneg

private theorem ofReal_normalizedSelfConvolution
    {h : ℝ → ℝ} {C : ℝ} (hC : ∀ x, h x ≤ C) :
    (fun u ↦ ENNReal.ofReal (normalizedSelfConvolution h u)) =
      normalizedSelfConvolutionENNReal (fun x ↦ ENNReal.ofReal (h x)) := by
  funext u
  rw [normalizedSelfConvolution]
  apply ENNReal.ofReal_toReal
  have hle := normalizedSelfConvolutionENNReal_le
    (h := fun x ↦ ENNReal.ofReal (h x)) (C := ENNReal.ofReal C)
    (fun x ↦ ENNReal.ofReal_le_ofReal (hC x)) u
  exact ne_of_lt (hle.trans_lt (by simp))

private theorem isLogConcave_normalizedSelfConvolution_of_le
    {h : ℝ → ℝ} (hh_meas : Measurable h)
    {C : ℝ} (hC : ∀ x, h x ≤ C)
    (hh_lc : IsLogConcave (fun x ↦ ENNReal.ofReal (h x))) :
    IsLogConcave (fun u ↦ ENNReal.ofReal (normalizedSelfConvolution h u)) := by
  rw [ofReal_normalizedSelfConvolution hC]
  exact isLogConcave_normalizedSelfConvolutionENNReal hh_meas.ennreal_ofReal hh_lc

private theorem isBounded_range_normalizedSelfConvolution_of_le
    {h : ℝ → ℝ} (hh_nonneg : ∀ x, 0 ≤ h x)
    {C : ℝ} (hC : ∀ x, h x ≤ C) :
    Bornology.IsBounded (Set.range (normalizedSelfConvolution h)) := by
  apply (Metric.isBounded_Icc (0 : ℝ) (C ^ 2)).subset
  rintro y ⟨u, rfl⟩
  refine ⟨normalizedSelfConvolution_nonneg h u, ?_⟩
  rw [normalizedSelfConvolution]
  have hle := normalizedSelfConvolutionENNReal_le
    (h := fun x ↦ ENNReal.ofReal (h x)) (C := ENNReal.ofReal C)
    (fun x ↦ ENNReal.ofReal_le_ofReal (hC x)) u
  have hC_nonneg : 0 ≤ C := le_trans (hh_nonneg 0) (hC 0)
  simpa [hC_nonneg, pow_two] using ENNReal.toReal_mono (by simp) hle

private def normalizedAverage (p : ℝ × ℝ) : ℝ :=
  (p.1 + p.2) / Real.sqrt 2

private theorem measurable_normalizedAverage : Measurable normalizedAverage := by
  exact (measurable_fst.add measurable_snd).div_const _

private theorem rotation_pi_div_four_apply (p : ℝ × ℝ) :
    ContinuousLinearMap.rotation (Real.pi / 4) p =
      ((p.1 + p.2) / Real.sqrt 2, (p.2 - p.1) / Real.sqrt 2) := by
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsqrt_sq : Real.sqrt 2 ^ 2 = 2 := by norm_num
  ext
  · simp only [ContinuousLinearMap.rotation_apply, Real.cos_pi_div_four,
      Real.sin_pi_div_four, smul_eq_mul]
    field_simp [ne_of_gt hsqrt_pos]
    rw [hsqrt_sq]
  · simp only [ContinuousLinearMap.rotation_apply, Real.cos_pi_div_four,
      Real.sin_pi_div_four, smul_eq_mul]
    field_simp [ne_of_gt hsqrt_pos]
    rw [hsqrt_sq]
    ring

private theorem lintegral_mul_normalizedSelfConvolutionENNReal
    {h φ : ℝ → ℝ≥0∞} (hh : Measurable h) (hφ : Measurable φ) :
    (∫⁻ u, φ u * normalizedSelfConvolutionENNReal h u ∂gaussianReal 0 1) =
      ∫⁻ p : ℝ × ℝ, φ (normalizedAverage p) * (h p.1 * h p.2)
        ∂(gaussianReal 0 1).prod (gaussianReal 0 1) := by
  let K : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    φ p.1 * (h ((p.1 + p.2) / Real.sqrt 2) * h ((p.1 - p.2) / Real.sqrt 2))
  have hK : Measurable K :=
    (hφ.comp measurable_fst).mul
      ((hh.comp ((measurable_fst.add measurable_snd).div_const _)).mul
        (hh.comp ((measurable_fst.sub measurable_snd).div_const _)))
  have hrot : MeasurePreserving (ContinuousLinearMap.rotation (E := ℝ) (Real.pi / 4))
      ((gaussianReal 0 1).prod (gaussianReal 0 1))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    ⟨(ContinuousLinearMap.rotation (E := ℝ) (Real.pi / 4)).measurable,
      IsGaussian.map_rotation_eq_self (by simp) (Real.pi / 4)⟩
  calc
    (∫⁻ u, φ u * normalizedSelfConvolutionENNReal h u ∂gaussianReal 0 1) =
        ∫⁻ p : ℝ × ℝ, K p
          ∂(gaussianReal 0 1).prod (gaussianReal 0 1) := by
      rw [MeasureTheory.lintegral_prod _ hK.aemeasurable]
      apply lintegral_congr
      intro u
      rw [normalizedSelfConvolutionENNReal, ← lintegral_const_mul]
      exact ((hh.comp ((measurable_const.add measurable_id).div_const _)).mul
        (hh.comp ((measurable_const.sub measurable_id).div_const _)))
    _ = ∫⁻ p : ℝ × ℝ,
          K (ContinuousLinearMap.rotation (Real.pi / 4) p)
          ∂(gaussianReal 0 1).prod (gaussianReal 0 1) :=
      (hrot.lintegral_comp hK).symm
    _ = ∫⁻ p : ℝ × ℝ, φ (normalizedAverage p) * (h p.1 * h p.2)
          ∂(gaussianReal 0 1).prod (gaussianReal 0 1) := by
      apply lintegral_congr
      intro p
      rw [rotation_pi_div_four_apply]
      simp only [K, normalizedAverage]
      have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
      have hsqrt_sq : Real.sqrt 2 ^ 2 = 2 := by norm_num
      have hplus :
          ((p.1 + p.2) / Real.sqrt 2 + (p.2 - p.1) / Real.sqrt 2) /
              Real.sqrt 2 = p.2 := by
        field_simp [ne_of_gt hsqrt_pos]
        rw [hsqrt_sq]
        ring
      have hminus :
          ((p.1 + p.2) / Real.sqrt 2 - (p.2 - p.1) / Real.sqrt 2) /
              Real.sqrt 2 = p.1 := by
        field_simp [ne_of_gt hsqrt_pos]
        rw [hsqrt_sq]
        ring
      rw [hplus, hminus, mul_comm (h p.2)]

private theorem map_normalizedAverage_prod_withDensity
    {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    Measure.map normalizedAverage
        (((gaussianReal 0 1).withDensity h).prod
          ((gaussianReal 0 1).withDensity h)) =
      (gaussianReal 0 1).withDensity (normalizedSelfConvolutionENNReal h) := by
  classical
  rw [prod_withDensity hh hh]
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply measurable_normalizedAverage hs,
    withDensity_apply _ hs, withDensity_apply _
      (measurable_normalizedAverage hs), ← lintegral_indicator hs,
    ← lintegral_indicator (measurable_normalizedAverage hs)]
  let φ : ℝ → ℝ≥0∞ := s.indicator (fun _ ↦ 1)
  have hφ : Measurable φ := measurable_const.indicator hs
  change (∫⁻ a : ℝ × ℝ,
      if normalizedAverage a ∈ s then h a.1 * h a.2 else 0
        ∂(gaussianReal 0 1).prod (gaussianReal 0 1)) =
    ∫⁻ a : ℝ, if a ∈ s then normalizedSelfConvolutionENNReal h a else 0
      ∂gaussianReal 0 1
  simpa only [φ, Set.indicator, Function.comp_apply, ite_mul, one_mul, zero_mul] using
    (lintegral_mul_normalizedSelfConvolutionENNReal hh hφ).symm

private theorem normalizedSelfConvolution_law_of_le
    {h : ℝ → ℝ} (hh_meas : Measurable h)
    {C : ℝ} (hC : ∀ x, h x ≤ C) :
    Measure.map (fun p : ℝ × ℝ ↦ (p.1 + p.2) / Real.sqrt 2)
        (((gaussianReal 0 1).withDensity (fun x ↦ ENNReal.ofReal (h x))).prod
          ((gaussianReal 0 1).withDensity (fun x ↦ ENNReal.ofReal (h x)))) =
      (gaussianReal 0 1).withDensity
        (fun u ↦ ENNReal.ofReal (normalizedSelfConvolution h u)) := by
  change Measure.map normalizedAverage _ = _
  rw [ofReal_normalizedSelfConvolution hC]
  exact map_normalizedAverage_prod_withDensity hh_meas.ennreal_ofReal

private theorem integrable_of_measurable_nonneg_le
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    {C : ℝ} (hC : ∀ x, f x ≤ C) :
    Integrable f (gaussianReal 0 1) := by
  have hC_nonneg : 0 ≤ C := le_trans (hf_nonneg 0) (hC 0)
  refine Integrable.mono' (integrable_const C) hf_meas.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg x)]
  exact hC x

private theorem withDensity_ofReal_mass
    {h : ℝ → ℝ} (hh_meas : Measurable h) (hh_nonneg : ∀ x, 0 ≤ h x)
    {C : ℝ} (hC : ∀ x, h x ≤ C)
    (hh_mass : ∫ x, h x ∂gaussianReal 0 1 = 1) :
    ((gaussianReal 0 1).withDensity (fun x ↦ ENNReal.ofReal (h x))) Set.univ = 1 := by
  have hh_int := integrable_of_measurable_nonneg_le hh_meas hh_nonneg hC
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hh_int (ae_of_all _ hh_nonneg), hh_mass]
  simp

private theorem memLp_id_withDensity_ofReal_of_le
    {h : ℝ → ℝ} (hh_meas : Measurable h) (hh_nonneg : ∀ x, 0 ≤ h x)
    {C : ℝ} (hC : ∀ x, h x ≤ C) :
    MemLp id 2 ((gaussianReal 0 1).withDensity (fun x ↦ ENNReal.ofReal (h x))) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop),
    integrable_withDensity_iff hh_meas.ennreal_ofReal (by simp)]
  have hbase := (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).integrable_sq
  refine Integrable.mono' (hbase.mul_const C) (by fun_prop) ?_
  filter_upwards with x
  simp only [id_eq, ENNReal.toReal_ofReal (hh_nonneg x), Real.norm_eq_abs]
  rw [abs_of_nonneg (mul_nonneg (sq_nonneg x) (hh_nonneg x))]
  exact mul_le_mul_of_nonneg_left (hC x) (sq_nonneg x)

private theorem withDensity_normalized_mass
    {h : ℝ → ℝ} (hh_meas : Measurable h) (hh_nonneg : ∀ x, 0 ≤ h x)
    {C : ℝ} (hC : ∀ x, h x ≤ C)
    (hh_mass : ∫ x, h x ∂gaussianReal 0 1 = 1) :
    ((gaussianReal 0 1).withDensity
      (fun u ↦ ENNReal.ofReal (normalizedSelfConvolution h u))) Set.univ = 1 := by
  let ν := (gaussianReal 0 1).withDensity (fun x ↦ ENNReal.ofReal (h x))
  have hν : ν Set.univ = 1 := by
    simpa only [ν] using withDensity_ofReal_mass hh_meas hh_nonneg hC hh_mass
  have hlaw := normalizedSelfConvolution_law_of_le hh_meas hC
  rw [← hlaw, Measure.map_apply (by fun_prop) MeasurableSet.univ]
  rw [Set.preimage_univ]
  rw [show (Set.univ : Set (ℝ × ℝ)) = Set.univ ×ˢ Set.univ by ext; simp,
    Measure.prod_prod]
  simpa only [ν, one_mul] using congrArg₂ (fun a b : ℝ≥0∞ ↦ a * b) hν hν

private theorem integral_normalizedSelfConvolution_eq_one_of_le
    {h : ℝ → ℝ} (hh_meas : Measurable h) (hh_nonneg : ∀ x, 0 ≤ h x)
    {C : ℝ} (hC : ∀ x, h x ≤ C)
    (hh_mass : ∫ x, h x ∂gaussianReal 0 1 = 1) :
    ∫ u, normalizedSelfConvolution h u ∂gaussianReal 0 1 = 1 := by
  have hD_meas := measurable_normalizedSelfConvolution hh_meas
  have hD_nonneg := normalizedSelfConvolution_nonneg h
  have hD_bound (u : ℝ) : normalizedSelfConvolution h u ≤ C ^ 2 := by
    have hle := normalizedSelfConvolutionENNReal_le
      (h := fun x ↦ ENNReal.ofReal (h x)) (C := ENNReal.ofReal C)
      (fun x ↦ ENNReal.ofReal_le_ofReal (hC x)) u
    have hC_nonneg : 0 ≤ C := le_trans (hh_nonneg 0) (hC 0)
    simpa [normalizedSelfConvolution, hC_nonneg, pow_two] using
      ENNReal.toReal_mono (by simp) hle
  have hD_int := integrable_of_measurable_nonneg_le hD_meas hD_nonneg hD_bound
  have hmass := withDensity_normalized_mass hh_meas hh_nonneg hC hh_mass
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hD_int (ae_of_all _ hD_nonneg)] at hmass
  have hnonneg : 0 ≤ ∫ u, normalizedSelfConvolution h u ∂gaussianReal 0 1 :=
    integral_nonneg hD_nonneg
  simpa [ENNReal.ofReal_eq_one, hnonneg] using hmass

private theorem integral_id_normalizedSelfConvolution_eq_zero
    {h : ℝ → ℝ} (hh_meas : Measurable h) (hh_nonneg : ∀ x, 0 ≤ h x)
    {C : ℝ} (hC : ∀ x, h x ≤ C)
    (hh_mass : ∫ x, h x ∂gaussianReal 0 1 = 1)
    (hh_mean : ∫ x, x ∂((gaussianReal 0 1).withDensity
      (fun x ↦ ENNReal.ofReal (h x))) = 0) :
    ∫ u, u ∂((gaussianReal 0 1).withDensity
      (fun u ↦ ENNReal.ofReal (normalizedSelfConvolution h u))) = 0 := by
  let ν := (gaussianReal 0 1).withDensity (fun x ↦ ENNReal.ofReal (h x))
  have hν : ν Set.univ = 1 := by
    simpa only [ν] using withDensity_ofReal_mass hh_meas hh_nonneg hC hh_mass
  letI : IsProbabilityMeasure ν := ⟨hν⟩
  have hh_memLp := memLp_id_withDensity_ofReal_of_le hh_meas hh_nonneg hC
  have hh_memLpν : MemLp id 2 ν := by simpa only [ν] using hh_memLp
  change ∫ x, x ∂ν = 0 at hh_mean
  have hlaw := normalizedSelfConvolution_law_of_le hh_meas hC
  rw [← hlaw, integral_map (by fun_prop) (by fun_prop)]
  change ∫ p : ℝ × ℝ, (p.1 + p.2) / Real.sqrt 2 ∂ν.prod ν = 0
  have hfst : Integrable (fun p : ℝ × ℝ ↦ p.1) (ν.prod ν) :=
    (hh_memLpν.comp_fst ν).integrable (by norm_num)
  have hsnd : Integrable (fun p : ℝ × ℝ ↦ p.2) (ν.prod ν) :=
    (hh_memLpν.comp_snd ν).integrable (by norm_num)
  have hifst : (∫ p : ℝ × ℝ, p.1 ∂ν.prod ν) = ∫ x, x ∂ν := by
    simpa only [id_eq, probReal_univ, one_smul] using
      (integral_fun_fst (μ := ν) (ν := ν) id)
  have hisnd : (∫ p : ℝ × ℝ, p.2 ∂ν.prod ν) = ∫ x, x ∂ν := by
    simpa only [id_eq, probReal_univ, one_smul] using
      (integral_fun_snd (μ := ν) (ν := ν) id)
  rw [integral_div, integral_add hfst hsnd, hifst, hisnd, hh_mean]
  simp

private theorem integral_mul_normalizedSelfConvolution_eq_zero_of_le
    {h : ℝ → ℝ} (hh_meas : Measurable h) (hh_nonneg : ∀ x, 0 ≤ h x)
    {C : ℝ} (hC : ∀ x, h x ≤ C)
    (hh_mass : ∫ x, h x ∂gaussianReal 0 1 = 1)
    (hh_barycenter : ∫ x, x * h x ∂gaussianReal 0 1 = 0) :
    ∫ u, u * normalizedSelfConvolution h u ∂gaussianReal 0 1 = 0 := by
  have hh_mean : ∫ x, x ∂((gaussianReal 0 1).withDensity
      (fun x ↦ ENNReal.ofReal (h x))) = 0 := by
    change ∫ x, id x ∂((gaussianReal 0 1).withDensity
      (fun x ↦ ENNReal.ofReal (h x))) = 0
    rw [integral_withDensity_eq_integral_toReal_smul hh_meas.ennreal_ofReal
      (by simp) id]
    simpa only [id_eq, ENNReal.toReal_ofReal (hh_nonneg _), smul_eq_mul,
      mul_comm] using hh_barycenter
  have hout := integral_id_normalizedSelfConvolution_eq_zero
    hh_meas hh_nonneg hC hh_mass hh_mean
  change (∫ u, id u ∂((gaussianReal 0 1).withDensity
    (fun u ↦ ENNReal.ofReal (normalizedSelfConvolution h u)))) = 0 at hout
  rw [integral_withDensity_eq_integral_toReal_smul
    (measurable_normalizedSelfConvolution hh_meas).ennreal_ofReal
    (by simp) id] at hout
  simpa only [id_eq,
    ENNReal.toReal_ofReal (normalizedSelfConvolution_nonneg h _), smul_eq_mul,
    mul_comm] using hout

private theorem variance_id_normalizedSelfConvolution_of_le
    {h : ℝ → ℝ} (hh_meas : Measurable h) (hh_nonneg : ∀ x, 0 ≤ h x)
    {C : ℝ} (hC : ∀ x, h x ≤ C)
    (hh_mass : ∫ x, h x ∂gaussianReal 0 1 = 1) :
    Var[id; (gaussianReal 0 1).withDensity
        (fun u ↦ ENNReal.ofReal (normalizedSelfConvolution h u))] =
      Var[id; (gaussianReal 0 1).withDensity (fun x ↦ ENNReal.ofReal (h x))] := by
  let ν := (gaussianReal 0 1).withDensity (fun x ↦ ENNReal.ofReal (h x))
  have hν : ν Set.univ = 1 := by
    simpa only [ν] using withDensity_ofReal_mass hh_meas hh_nonneg hC hh_mass
  letI : IsProbabilityMeasure ν := ⟨hν⟩
  have hh_memLp := memLp_id_withDensity_ofReal_of_le hh_meas hh_nonneg hC
  have hh_memLpν : MemLp id 2 ν := by simpa only [ν] using hh_memLp
  have hlaw := normalizedSelfConvolution_law_of_le hh_meas hC
  rw [← hlaw, variance_id_map (by fun_prop)]
  change Var[fun p : ℝ × ℝ ↦ (p.1 + p.2) / Real.sqrt 2; ν.prod ν] =
    Var[id; ν]
  have hadd := variance_add_prod (X := id) (Y := id) hh_memLpν hh_memLpν
  rw [show (fun p : ℝ × ℝ ↦ (p.1 + p.2) / Real.sqrt 2) =
      fun p ↦ (Real.sqrt 2)⁻¹ * (id p.1 + id p.2) by
        funext p
        simp only [id_eq]
        ring,
    variance_const_mul, hadd]
  have hsqrt_sq : Real.sqrt 2 ^ 2 = 2 := by norm_num
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  field_simp [hsqrt_ne]
  rw [hsqrt_sq]
  ring

private theorem exists_upper_bound_of_isBounded_range
    {h : ℝ → ℝ} (hh_nonneg : ∀ x, 0 ≤ h x)
    (hh_bounded : Bornology.IsBounded (Set.range h)) :
    ∃ C : ℝ, ∀ x, h x ≤ C := by
  obtain ⟨C, hC⟩ := hh_bounded.exists_norm_le
  refine ⟨C, fun x ↦ ?_⟩
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hh_nonneg x)] using
    hC (h x) ⟨x, rfl⟩

theorem isBounded_range_normalizedSelfConvolution
    {h : ℝ → ℝ} (hh_nonneg : ∀ x, 0 ≤ h x)
    (hh_bounded : Bornology.IsBounded (Set.range h)) :
    Bornology.IsBounded (Set.range (normalizedSelfConvolution h)) := by
  obtain ⟨C, hC⟩ := exists_upper_bound_of_isBounded_range hh_nonneg hh_bounded
  exact isBounded_range_normalizedSelfConvolution_of_le hh_nonneg hC

theorem isLogConcave_normalizedSelfConvolution
    {h : ℝ → ℝ} (hh_meas : Measurable h) (hh_nonneg : ∀ x, 0 ≤ h x)
    (hh_bounded : Bornology.IsBounded (Set.range h))
    (hh_lc : IsLogConcave (fun x ↦ ENNReal.ofReal (h x))) :
    IsLogConcave (fun u ↦ ENNReal.ofReal (normalizedSelfConvolution h u)) := by
  obtain ⟨C, hC⟩ := exists_upper_bound_of_isBounded_range hh_nonneg hh_bounded
  exact isLogConcave_normalizedSelfConvolution_of_le hh_meas hC hh_lc

/-- Equality of finite density measures with the normalized-average pushforward.

When the input has mass one, this is an equality of probability laws. -/
theorem normalizedSelfConvolution_law
    {h : ℝ → ℝ} (hh_meas : Measurable h) (hh_nonneg : ∀ x, 0 ≤ h x)
    (hh_bounded : Bornology.IsBounded (Set.range h)) :
    Measure.map (fun p : ℝ × ℝ ↦ (p.1 + p.2) / Real.sqrt 2)
        (((gaussianReal 0 1).withDensity (fun x ↦ ENNReal.ofReal (h x))).prod
          ((gaussianReal 0 1).withDensity (fun x ↦ ENNReal.ofReal (h x)))) =
      (gaussianReal 0 1).withDensity
        (fun u ↦ ENNReal.ofReal (normalizedSelfConvolution h u)) := by
  obtain ⟨C, hC⟩ := exists_upper_bound_of_isBounded_range hh_nonneg hh_bounded
  exact normalizedSelfConvolution_law_of_le hh_meas hC

theorem integral_normalizedSelfConvolution_eq_one
    {h : ℝ → ℝ} (hh_meas : Measurable h) (hh_nonneg : ∀ x, 0 ≤ h x)
    (hh_bounded : Bornology.IsBounded (Set.range h))
    (hh_mass : ∫ x, h x ∂gaussianReal 0 1 = 1) :
    ∫ u, normalizedSelfConvolution h u ∂gaussianReal 0 1 = 1 := by
  obtain ⟨C, hC⟩ := exists_upper_bound_of_isBounded_range hh_nonneg hh_bounded
  exact integral_normalizedSelfConvolution_eq_one_of_le
    hh_meas hh_nonneg hC hh_mass

theorem integral_mul_normalizedSelfConvolution_eq_zero
    {h : ℝ → ℝ} (hh_meas : Measurable h) (hh_nonneg : ∀ x, 0 ≤ h x)
    (hh_bounded : Bornology.IsBounded (Set.range h))
    (hh_mass : ∫ x, h x ∂gaussianReal 0 1 = 1)
    (hh_barycenter : ∫ x, x * h x ∂gaussianReal 0 1 = 0) :
    ∫ u, u * normalizedSelfConvolution h u ∂gaussianReal 0 1 = 0 := by
  obtain ⟨C, hC⟩ := exists_upper_bound_of_isBounded_range hh_nonneg hh_bounded
  exact integral_mul_normalizedSelfConvolution_eq_zero_of_le
    hh_meas hh_nonneg hC hh_mass hh_barycenter

theorem variance_id_normalizedSelfConvolution
    {h : ℝ → ℝ} (hh_meas : Measurable h) (hh_nonneg : ∀ x, 0 ≤ h x)
    (hh_bounded : Bornology.IsBounded (Set.range h))
    (hh_mass : ∫ x, h x ∂gaussianReal 0 1 = 1) :
    Var[id; (gaussianReal 0 1).withDensity
        (fun u ↦ ENNReal.ofReal (normalizedSelfConvolution h u))] =
      Var[id; (gaussianReal 0 1).withDensity (fun x ↦ ENNReal.ofReal (h x))] := by
  obtain ⟨C, hC⟩ := exists_upper_bound_of_isBounded_range hh_nonneg hh_bounded
  exact variance_id_normalizedSelfConvolution_of_le
    hh_meas hh_nonneg hC hh_mass

end WeakSimplex

end
end


-- ===== module Solutions.WSC.Product.DyadicCLT =====
section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory Topology

namespace WeakSimplex

/-- The `r`-fold normalized self-convolution of a scalar factor. -/
def iteratedNormalizedSelfConvolution (h : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => h
  | r + 1 => normalizedSelfConvolution (iteratedNormalizedSelfConvolution h r)

theorem measurable_iteratedNormalizedSelfConvolution
    {h : ℝ → ℝ} (hh : Measurable h) (r : ℕ) :
    Measurable (iteratedNormalizedSelfConvolution h r) := by
  induction r with
  | zero => simpa [iteratedNormalizedSelfConvolution] using hh
  | succ r ih =>
      simpa [iteratedNormalizedSelfConvolution] using
        measurable_normalizedSelfConvolution ih

theorem iteratedNormalizedSelfConvolution_nonneg
    {h : ℝ → ℝ} (hh : ∀ x, 0 ≤ h x) (r : ℕ) (x : ℝ) :
    0 ≤ iteratedNormalizedSelfConvolution h r x := by
  induction r with
  | zero => simpa [iteratedNormalizedSelfConvolution] using hh x
  | succ r ih =>
      simpa [iteratedNormalizedSelfConvolution] using
        normalizedSelfConvolution_nonneg (iteratedNormalizedSelfConvolution h r) x

theorem isBounded_range_iteratedNormalizedSelfConvolution
    {h : ℝ → ℝ} (hh_nonneg : ∀ x, 0 ≤ h x)
    (hh_bounded : Bornology.IsBounded (Set.range h)) (r : ℕ) :
    Bornology.IsBounded (Set.range (iteratedNormalizedSelfConvolution h r)) := by
  induction r with
  | zero => simpa [iteratedNormalizedSelfConvolution] using hh_bounded
  | succ r ih =>
      simpa [iteratedNormalizedSelfConvolution] using
        isBounded_range_normalizedSelfConvolution
          (iteratedNormalizedSelfConvolution_nonneg hh_nonneg r) ih

theorem isLogConcave_iteratedNormalizedSelfConvolution
    {h : ℝ → ℝ} (hh_meas : Measurable h) (hh_nonneg : ∀ x, 0 ≤ h x)
    (hh_bounded : Bornology.IsBounded (Set.range h))
    (hh_lc : IsLogConcave (fun x ↦ ENNReal.ofReal (h x))) (r : ℕ) :
    IsLogConcave
      (fun x ↦ ENNReal.ofReal (iteratedNormalizedSelfConvolution h r x)) := by
  induction r with
  | zero => simpa [iteratedNormalizedSelfConvolution] using hh_lc
  | succ r ih =>
      simpa [iteratedNormalizedSelfConvolution] using
        isLogConcave_normalizedSelfConvolution
          (measurable_iteratedNormalizedSelfConvolution hh_meas r)
          (iteratedNormalizedSelfConvolution_nonneg hh_nonneg r)
          (isBounded_range_iteratedNormalizedSelfConvolution hh_nonneg hh_bounded r) ih

theorem integral_iteratedNormalizedSelfConvolution_eq_one
    {h : ℝ → ℝ} (hh_meas : Measurable h) (hh_nonneg : ∀ x, 0 ≤ h x)
    (hh_bounded : Bornology.IsBounded (Set.range h))
    (hh_mass : ∫ x, h x ∂gaussianReal 0 1 = 1) (r : ℕ) :
    ∫ x, iteratedNormalizedSelfConvolution h r x ∂gaussianReal 0 1 = 1 := by
  induction r with
  | zero => simpa [iteratedNormalizedSelfConvolution] using hh_mass
  | succ r ih =>
      simpa [iteratedNormalizedSelfConvolution] using
        integral_normalizedSelfConvolution_eq_one
          (measurable_iteratedNormalizedSelfConvolution hh_meas r)
          (iteratedNormalizedSelfConvolution_nonneg hh_nonneg r)
          (isBounded_range_iteratedNormalizedSelfConvolution hh_nonneg hh_bounded r) ih

theorem integral_mul_iteratedNormalizedSelfConvolution_eq_zero
    {h : ℝ → ℝ} (hh_meas : Measurable h) (hh_nonneg : ∀ x, 0 ≤ h x)
    (hh_bounded : Bornology.IsBounded (Set.range h))
    (hh_mass : ∫ x, h x ∂gaussianReal 0 1 = 1)
    (hh_barycenter : ∫ x, x * h x ∂gaussianReal 0 1 = 0) (r : ℕ) :
    ∫ x, x * iteratedNormalizedSelfConvolution h r x ∂gaussianReal 0 1 = 0 := by
  induction r with
  | zero => simpa [iteratedNormalizedSelfConvolution] using hh_barycenter
  | succ r ih =>
      simpa [iteratedNormalizedSelfConvolution] using
        integral_mul_normalizedSelfConvolution_eq_zero
          (measurable_iteratedNormalizedSelfConvolution hh_meas r)
          (iteratedNormalizedSelfConvolution_nonneg hh_nonneg r)
          (isBounded_range_iteratedNormalizedSelfConvolution hh_nonneg hh_bounded r)
          (integral_iteratedNormalizedSelfConvolution_eq_one
            hh_meas hh_nonneg hh_bounded hh_mass r) ih

theorem variance_id_iteratedNormalizedSelfConvolution
    {h : ℝ → ℝ} (hh_meas : Measurable h) (hh_nonneg : ∀ x, 0 ≤ h x)
    (hh_bounded : Bornology.IsBounded (Set.range h))
    (hh_mass : ∫ x, h x ∂gaussianReal 0 1 = 1) (r : ℕ) :
    Var[id; (gaussianReal 0 1).withDensity
        (fun x ↦ ENNReal.ofReal (iteratedNormalizedSelfConvolution h r x))] =
      Var[id; (gaussianReal 0 1).withDensity (fun x ↦ ENNReal.ofReal (h x))] := by
  induction r with
  | zero => rfl
  | succ r ih =>
      calc
        Var[id; (gaussianReal 0 1).withDensity
            (fun x ↦ ENNReal.ofReal (iteratedNormalizedSelfConvolution h (r + 1) x))] =
            Var[id; (gaussianReal 0 1).withDensity
              (fun x ↦ ENNReal.ofReal (iteratedNormalizedSelfConvolution h r x))] := by
          simpa [iteratedNormalizedSelfConvolution] using
            variance_id_normalizedSelfConvolution
              (measurable_iteratedNormalizedSelfConvolution hh_meas r)
              (iteratedNormalizedSelfConvolution_nonneg hh_nonneg r)
              (isBounded_range_iteratedNormalizedSelfConvolution hh_nonneg hh_bounded r)
              (integral_iteratedNormalizedSelfConvolution_eq_one
                hh_meas hh_nonneg hh_bounded hh_mass r)
        _ = Var[id; (gaussianReal 0 1).withDensity
            (fun x ↦ ENNReal.ofReal (h x))] := ih

private def gaussianDensityMeasure (h : ℝ → ℝ) : Measure ℝ :=
  (gaussianReal 0 1).withDensity (fun x ↦ ENNReal.ofReal (h x))

private theorem isProbabilityMeasure_gaussianDensityMeasure
    {h : ℝ → ℝ} (hh_meas : Measurable h) (hh_nonneg : ∀ x, 0 ≤ h x)
    (hh_bounded : Bornology.IsBounded (Set.range h))
    (hh_mass : ∫ x, h x ∂gaussianReal 0 1 = 1) :
    IsProbabilityMeasure (gaussianDensityMeasure h) := by
  obtain ⟨C, hC⟩ := hh_bounded.exists_norm_le
  have hC_nonneg : 0 ≤ C := (norm_nonneg (h 0)).trans (hC (h 0) ⟨0, rfl⟩)
  have hh_int : Integrable h (gaussianReal 0 1) := by
    refine Integrable.mono' (integrable_const C) hh_meas.aestronglyMeasurable ?_
    filter_upwards with x
    simpa [abs_of_nonneg hC_nonneg] using hC (h x) ⟨x, rfl⟩
  refine ⟨?_⟩
  rw [gaussianDensityMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hh_int
      (Filter.Eventually.of_forall hh_nonneg), hh_mass]
  simp

theorem isProbabilityMeasure_iteratedNormalizedSelfConvolution
    {h : ℝ → ℝ} (hh_meas : Measurable h) (hh_nonneg : ∀ x, 0 ≤ h x)
    (hh_bounded : Bornology.IsBounded (Set.range h))
    (hh_mass : ∫ x, h x ∂gaussianReal 0 1 = 1) (r : ℕ) :
    IsProbabilityMeasure
      ((gaussianReal 0 1).withDensity
        (fun x ↦ ENNReal.ofReal (iteratedNormalizedSelfConvolution h r x))) := by
  simpa only [gaussianDensityMeasure] using
    isProbabilityMeasure_gaussianDensityMeasure
      (measurable_iteratedNormalizedSelfConvolution hh_meas r)
      (iteratedNormalizedSelfConvolution_nonneg hh_nonneg r)
      (isBounded_range_iteratedNormalizedSelfConvolution hh_nonneg hh_bounded r)
      (integral_iteratedNormalizedSelfConvolution_eq_one
        hh_meas hh_nonneg hh_bounded hh_mass r)

private theorem memLp_id_gaussianDensityMeasure
    {h : ℝ → ℝ} (hh_meas : Measurable h) (hh_nonneg : ∀ x, 0 ≤ h x)
    (hh_bounded : Bornology.IsBounded (Set.range h)) :
    MemLp id 2 (gaussianDensityMeasure h) := by
  obtain ⟨C, hC⟩ := hh_bounded.exists_norm_le
  have hle (x : ℝ) : h x ≤ C := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (hh_nonneg x)] using hC (h x) ⟨x, rfl⟩
  rw [gaussianDensityMeasure, memLp_two_iff_integrable_sq (by fun_prop),
    integrable_withDensity_iff hh_meas.ennreal_ofReal (by simp)]
  have hbase := (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).integrable_sq
  refine Integrable.mono' (hbase.mul_const C) (by fun_prop) ?_
  filter_upwards with x
  simp only [id_eq, ENNReal.toReal_ofReal (hh_nonneg x), Real.norm_eq_abs]
  rw [abs_of_nonneg (mul_nonneg (sq_nonneg x) (hh_nonneg x))]
  exact mul_le_mul_of_nonneg_left (hle x) (sq_nonneg x)

private theorem integral_id_gaussianDensityMeasure
    {h : ℝ → ℝ} (hh_meas : Measurable h) (hh_nonneg : ∀ x, 0 ≤ h x)
    (hh_barycenter : ∫ x, x * h x ∂gaussianReal 0 1 = 0) :
    ∫ x, x ∂gaussianDensityMeasure h = 0 := by
  change ∫ x, id x ∂((gaussianReal 0 1).withDensity
    (fun x ↦ ENNReal.ofReal (h x))) = 0
  rw [integral_withDensity_eq_integral_toReal_smul hh_meas.ennreal_ofReal (by simp) id]
  simpa only [id_eq, ENNReal.toReal_ofReal (hh_nonneg _), smul_eq_mul,
    mul_comm] using hh_barycenter

private theorem variance_id_gaussianDensityMeasure_ne_zero
    {h : ℝ → ℝ} (hh_meas : Measurable h) (hh_nonneg : ∀ x, 0 ≤ h x)
    (hh_bounded : Bornology.IsBounded (Set.range h))
    (hh_mass : ∫ x, h x ∂gaussianReal 0 1 = 1) :
    Var[id; gaussianDensityMeasure h] ≠ 0 := by
  haveI : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  let ν := gaussianDensityMeasure h
  haveI : NullSingletonClass ν := by
    dsimp only [ν, gaussianDensityMeasure]
    infer_instance
  have hν : IsProbabilityMeasure ν := by
    simpa only [ν] using
      isProbabilityMeasure_gaussianDensityMeasure hh_meas hh_nonneg hh_bounded hh_mass
  letI := hν
  have hmem : MemLp id 2 ν := by
    simpa only [ν] using memLp_id_gaussianDensityMeasure hh_meas hh_nonneg hh_bounded
  intro hvar
  have hconst : ∀ᵐ x ∂ν, id x = ν[id] :=
    ae_eq_integral_of_variance_eq_zero hmem hvar
  have hne : ∀ᵐ x ∂ν, id x ≠ ν[id] := by
    simpa only [id_eq] using ν.ae_ne ν[id]
  have hfalse : ∀ᵐ _x ∂ν, False := by
    filter_upwards [hconst, hne] with x hx hnx
    exact hnx hx
  exact hfalse.exists.elim fun _ hx ↦ hx

theorem variance_id_withDensity_ofReal_pos
    {h : ℝ → ℝ} (hh_meas : Measurable h) (hh_nonneg : ∀ x, 0 ≤ h x)
    (hh_bounded : Bornology.IsBounded (Set.range h))
    (hh_mass : ∫ x, h x ∂gaussianReal 0 1 = 1) :
    0 < Var[id; (gaussianReal 0 1).withDensity
      (fun x ↦ ENNReal.ofReal (h x))] := by
  apply lt_of_le_of_ne (variance_nonneg _ _)
  simpa only [gaussianDensityMeasure] using
    (variance_id_gaussianDensityMeasure_ne_zero
      hh_meas hh_nonneg hh_bounded hh_mass).symm

private def iteratedNormalizedAverageLaw (ν : Measure ℝ) : ℕ → Measure ℝ
  | 0 => ν
  | r + 1 =>
      Measure.map (fun p : ℝ × ℝ ↦ (p.1 + p.2) / Real.sqrt 2)
        ((iteratedNormalizedAverageLaw ν r).prod (iteratedNormalizedAverageLaw ν r))

private theorem iteratedNormalizedSelfConvolution_law
    {h : ℝ → ℝ} (hh_meas : Measurable h) (hh_nonneg : ∀ x, 0 ≤ h x)
    (hh_bounded : Bornology.IsBounded (Set.range h)) (r : ℕ) :
    iteratedNormalizedAverageLaw (gaussianDensityMeasure h) r =
      gaussianDensityMeasure (iteratedNormalizedSelfConvolution h r) := by
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [iteratedNormalizedAverageLaw, ih, iteratedNormalizedSelfConvolution]
      simpa only [gaussianDensityMeasure] using
        normalizedSelfConvolution_law
          (measurable_iteratedNormalizedSelfConvolution hh_meas r)
          (iteratedNormalizedSelfConvolution_nonneg hh_nonneg r)
          (isBounded_range_iteratedNormalizedSelfConvolution hh_nonneg hh_bounded r)

private def dyadicConvolution (ν : Measure ℝ) : ℕ → Measure ℝ
  | 0 => ν
  | r + 1 => dyadicConvolution ν r ∗ dyadicConvolution ν r

private def realScale (a : ℝ) : ℝ →L[ℝ] ℝ :=
  a • ContinuousLinearMap.id ℝ ℝ

private theorem realScale_apply (a x : ℝ) : realScale a x = a * x := by
  simp [realScale]

private def dyadicScale (r : ℕ) : ℝ :=
  (Real.sqrt 2)⁻¹ ^ r

private theorem sqrt_two_pow (r : ℕ) :
    Real.sqrt ((2 : ℝ) ^ r) = (Real.sqrt 2) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]

private theorem dyadicScale_eq_inv_sqrt_two_pow (r : ℕ) :
    dyadicScale r = (Real.sqrt ((2 ^ r : ℕ) : ℝ))⁻¹ := by
  rw [show ((2 ^ r : ℕ) : ℝ) = (2 : ℝ) ^ r by norm_num, sqrt_two_pow]
  exact inv_pow (Real.sqrt 2) r

private theorem normalizedAverageLaw_eq_map_conv
    (ν : Measure ℝ) [SFinite ν] :
    Measure.map (fun p : ℝ × ℝ ↦ (p.1 + p.2) / Real.sqrt 2) (ν.prod ν) =
      (ν ∗ ν).map (realScale (Real.sqrt 2)⁻¹) := by
  rw [Measure.conv, Measure.map_map (realScale (Real.sqrt 2)⁻¹).measurable
    measurable_add]
  congr 1
  funext p
  rw [Function.comp_apply, realScale_apply, div_eq_mul_inv, mul_comm]

private theorem sfinite_dyadicConvolution
    (ν : Measure ℝ) [SFinite ν] (r : ℕ) :
    SFinite (dyadicConvolution ν r) := by
  induction r with
  | zero => simpa [dyadicConvolution] using (inferInstance : SFinite ν)
  | succ r ih =>
      rw [dyadicConvolution]
      letI := ih
      infer_instance

private theorem iteratedNormalizedAverageLaw_eq_map_dyadicConvolution
    (ν : Measure ℝ) [SFinite ν] (r : ℕ) :
    iteratedNormalizedAverageLaw ν r =
      (dyadicConvolution ν r).map (realScale (dyadicScale r)) := by
  induction r with
  | zero => simp [iteratedNormalizedAverageLaw, dyadicConvolution, dyadicScale, realScale]
  | succ r ih =>
      letI := sfinite_dyadicConvolution ν r
      rw [iteratedNormalizedAverageLaw, ih, normalizedAverageLaw_eq_map_conv,
        dyadicConvolution]
      rw [← Measure.map_conv_continuousLinearMap (realScale (dyadicScale r))]
      rw [Measure.map_map (realScale (Real.sqrt 2)⁻¹).measurable
        (realScale (dyadicScale r)).measurable]
      congr 1
      funext x
      simp only [Function.comp_apply, realScale_apply, dyadicScale, pow_succ]
      ring

private theorem isFiniteMeasure_dyadicConvolution
    (ν : Measure ℝ) [IsFiniteMeasure ν] (r : ℕ) :
    IsFiniteMeasure (dyadicConvolution ν r) := by
  induction r with
  | zero => simpa [dyadicConvolution] using (inferInstance : IsFiniteMeasure ν)
  | succ r ih =>
      rw [dyadicConvolution]
      letI := ih
      infer_instance

private theorem charFun_dyadicConvolution
    (ν : Measure ℝ) [IsFiniteMeasure ν] (r : ℕ) (t : ℝ) :
    charFun (dyadicConvolution ν r) t = (charFun ν t) ^ (2 ^ r) := by
  induction r with
  | zero => simp [dyadicConvolution]
  | succ r ih =>
      letI := isFiniteMeasure_dyadicConvolution ν r
      rw [dyadicConvolution, charFun_conv, ih]
      simp only [pow_succ]
      rw [pow_mul, pow_two]

private theorem map_dyadicSum_eq_dyadicConvolution
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_law : ∀ i, HasLaw (X i) ν P)
    (hX_indep : iIndepFun X P) (r : ℕ) :
    P.map (fun omega ↦ ∑ k ∈ Finset.range (2 ^ r), X k omega) =
      dyadicConvolution ν r := by
  letI := isFiniteMeasure_dyadicConvolution ν r
  apply Measure.ext_of_charFun
  funext t
  have hsum := (hX_indep.restrict (Finset.range (2 ^ r))).charFun_map_fun_finsetSum_eq_prod
    (fun i _ ↦ (hX_meas i).aemeasurable)
  rw [congrFun hsum t, charFun_dyadicConvolution]
  simp_rw [(hX_law _).map_eq]
  simp

/-- The iterated density transform is the law of the normalized sum of `2 ^ r` iid copies. -/
theorem hasLaw_iteratedNormalizedSelfConvolution_dyadicSum
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : ℝ → ℝ} {X : ℕ → Ω → ℝ}
    (hh_meas : Measurable h) (hh_nonneg : ∀ x, 0 ≤ h x)
    (hh_bounded : Bornology.IsBounded (Set.range h))
    (hX_meas : ∀ i, Measurable (X i))
    (hX_law : ∀ i, HasLaw (X i)
      ((gaussianReal 0 1).withDensity (fun x ↦ ENNReal.ofReal (h x))) P)
    (hX_indep : iIndepFun X P) (r : ℕ) :
    HasLaw
      (fun omega ↦ (Real.sqrt ((2 ^ r : ℕ) : ℝ))⁻¹ *
        ∑ k ∈ Finset.range (2 ^ r), X k omega)
      ((gaussianReal 0 1).withDensity
        (fun x ↦ ENNReal.ofReal (iteratedNormalizedSelfConvolution h r x))) P := by
  let sumFun : Ω → ℝ := fun omega ↦ ∑ k ∈ Finset.range (2 ^ r), X k omega
  have hsum_meas : Measurable sumFun := by
    exact Finset.measurable_sum _ fun i _ ↦ hX_meas i
  have hX_law' : ∀ i, HasLaw (X i) (gaussianDensityMeasure h) P := by
    simpa only [gaussianDensityMeasure] using hX_law
  have hnu_prob : IsProbabilityMeasure (gaussianDensityMeasure h) := by
    exact (hX_law' 0).isProbabilityMeasure_iff.1 inferInstance
  letI := hnu_prob
  have hsum : P.map sumFun = dyadicConvolution (gaussianDensityMeasure h) r := by
    exact map_dyadicSum_eq_dyadicConvolution hX_meas hX_law' hX_indep r
  have hmap : P.map (fun omega ↦ dyadicScale r * sumFun omega) =
      gaussianDensityMeasure (iteratedNormalizedSelfConvolution h r) := by
    calc
      P.map (fun omega ↦ dyadicScale r * sumFun omega) =
          (P.map sumFun).map (realScale (dyadicScale r)) := by
        rw [Measure.map_map (realScale (dyadicScale r)).measurable hsum_meas]
        rfl
      _ = (dyadicConvolution (gaussianDensityMeasure h) r).map
          (realScale (dyadicScale r)) := by rw [hsum]
      _ = iteratedNormalizedAverageLaw (gaussianDensityMeasure h) r :=
        (iteratedNormalizedAverageLaw_eq_map_dyadicConvolution _ r).symm
      _ = gaussianDensityMeasure (iteratedNormalizedSelfConvolution h r) :=
        iteratedNormalizedSelfConvolution_law hh_meas hh_nonneg hh_bounded r
  refine ⟨?_, ?_⟩
  · exact hsum_meas.const_mul _ |>.aemeasurable
  · change P.map (fun omega ↦ (Real.sqrt ((2 ^ r : ℕ) : ℝ))⁻¹ * sumFun omega) =
      gaussianDensityMeasure (iteratedNormalizedSelfConvolution h r)
    rw [← dyadicScale_eq_inv_sqrt_two_pow]
    exact hmap

theorem tendstoInDistribution_iteratedNormalizedSelfConvolution
    {h : ℝ → ℝ} (hh_meas : Measurable h) (hh_nonneg : ∀ x, 0 ≤ h x)
    (hh_bounded : Bornology.IsBounded (Set.range h))
    (hh_mass : ∫ x, h x ∂gaussianReal 0 1 = 1)
    (hh_barycenter : ∫ x, x * h x ∂gaussianReal 0 1 = 0) :
    letI _ : ∀ r, IsProbabilityMeasure
      ((gaussianReal 0 1).withDensity
        (fun x ↦ ENNReal.ofReal (iteratedNormalizedSelfConvolution h r x))) :=
      fun r ↦ isProbabilityMeasure_iteratedNormalizedSelfConvolution
        hh_meas hh_nonneg hh_bounded hh_mass r
    TendstoInDistribution (fun _ : ℕ ↦ id) atTop id
      (fun r ↦ (gaussianReal 0 1).withDensity
        (fun x ↦ ENNReal.ofReal (iteratedNormalizedSelfConvolution h r x)))
      (gaussianReal 0
        Var[id; (gaussianReal 0 1).withDensity
          (fun x ↦ ENNReal.ofReal (h x))].toNNReal) := by
  letI iteratedProb : ∀ r, IsProbabilityMeasure
      ((gaussianReal 0 1).withDensity
        (fun x ↦ ENNReal.ofReal (iteratedNormalizedSelfConvolution h r x))) :=
    fun r ↦ isProbabilityMeasure_iteratedNormalizedSelfConvolution
      hh_meas hh_nonneg hh_bounded hh_mass r
  let ν := gaussianDensityMeasure h
  have hν : IsProbabilityMeasure ν := by
    simpa only [ν] using
      isProbabilityMeasure_gaussianDensityMeasure hh_meas hh_nonneg hh_bounded hh_mass
  letI := hν
  let P := Measure.infinitePi (fun _ : ℕ ↦ ν)
  letI : IsProbabilityMeasure P := by
    dsimp only [P]
    infer_instance
  let X : ℕ → (ℕ → ℝ) → ℝ := fun n omega ↦ omega n
  have hX_meas : ∀ n, Measurable (X n) := fun n ↦ measurable_pi_apply n
  have hX_law : ∀ n, HasLaw (X n) ν P := fun n ↦ by
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) n).hasLaw
  have hident : ∀ n, IdentDistrib (X n) (X 0) P P := fun n ↦
    ⟨(hX_meas n).aemeasurable, (hX_meas 0).aemeasurable,
      (hX_law n).map_eq.trans (hX_law 0).map_eq.symm⟩
  have hindep : iIndepFun X P := by
    simpa only [P, X, id_eq] using
      (iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν)
        (X := fun _ ↦ (id : ℝ → ℝ)) (fun _ ↦ measurable_id))
  have hmemν : MemLp id 2 ν := by
    simpa only [ν] using memLp_id_gaussianDensityMeasure hh_meas hh_nonneg hh_bounded
  have hX0_ident : IdentDistrib (X 0) id P ν :=
    ⟨(hX_meas 0).aemeasurable, measurable_id.aemeasurable, by
      simpa using (hX_law 0).map_eq⟩
  have hmemX : MemLp (X 0) 2 P := hX0_ident.memLp_iff.mpr hmemν
  have hmeanX : P[X 0] = 0 := by
    rw [(hX_law 0).integral_eq]
    exact integral_id_gaussianDensityMeasure hh_meas hh_nonneg hh_barycenter
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub
    (P := P) (P' := gaussianReal 0 Var[X 0; P].toNNReal)
    (X := X) (Y := id) (HasLaw.id) hmemX hindep hident
  have hvar : Var[X 0; P] = Var[id; ν] := (hX_law 0).variance_eq
  have hsubseq : Tendsto (fun r : ℕ ↦ 2 ^ r) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hdyadic : TendstoInDistribution
      (fun (r : ℕ) omega ↦
        (Real.sqrt ((2 ^ r : ℕ) : ℝ))⁻¹ *
          (∑ k ∈ Finset.range (2 ^ r), X k omega - ((2 ^ r : ℕ) : ℝ) * P[X 0]))
      atTop id (fun _ ↦ P) (gaussianReal 0 Var[X 0; P].toNNReal) := {
    forall_aemeasurable r := hclt.forall_aemeasurable (2 ^ r)
    aemeasurable_limit := hclt.aemeasurable_limit
    tendsto := hclt.tendsto.comp hsubseq
  }
  have hdyadic' : TendstoInDistribution
      (fun (r : ℕ) omega ↦ (Real.sqrt ((2 ^ r : ℕ) : ℝ))⁻¹ *
        ∑ k ∈ Finset.range (2 ^ r), X k omega)
      atTop id (fun _ ↦ P) (gaussianReal 0 Var[id; ν].toNNReal) := by
    rw [hvar] at hdyadic
    simpa only [hmeanX, mul_zero, sub_zero] using hdyadic
  refine ⟨fun _ ↦ measurable_id.aemeasurable, measurable_id.aemeasurable, ?_⟩
  have hlaw (r : ℕ) : HasLaw
      (fun omega ↦ (Real.sqrt ((2 ^ r : ℕ) : ℝ))⁻¹ *
        ∑ k ∈ Finset.range (2 ^ r), X k omega)
      ((gaussianReal 0 1).withDensity
        (fun x ↦ ENNReal.ofReal (iteratedNormalizedSelfConvolution h r x))) P := by
    simpa only [ν, gaussianDensityMeasure] using
      hasLaw_iteratedNormalizedSelfConvolution_dyadicSum
        hh_meas hh_nonneg hh_bounded hX_meas hX_law hindep r
  have hsource :
      (fun r ↦ ⟨Measure.map id
          ((gaussianReal 0 1).withDensity
            (fun x ↦ ENNReal.ofReal (iteratedNormalizedSelfConvolution h r x))),
          Measure.isProbabilityMeasure_map measurable_id.aemeasurable⟩ :
        ℕ → ProbabilityMeasure ℝ) =
      (fun r ↦ ⟨P.map (fun omega ↦ (Real.sqrt ((2 ^ r : ℕ) : ℝ))⁻¹ *
          ∑ k ∈ Finset.range (2 ^ r), X k omega),
          Measure.isProbabilityMeasure_map (hdyadic'.forall_aemeasurable r)⟩) := by
    funext r
    apply Subtype.ext
    change Measure.map id _ = P.map _
    rw [Measure.map_id, (hlaw r).map_eq]
  rw [hsource]
  simpa only [ν, gaussianDensityMeasure] using hdyadic'.tendsto

end WeakSimplex

end
end


-- ===== module Solutions.WSC.Product.PositiveLowerBound =====
section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace WeakSimplex

private theorem tendsto_measure_of_tendstoInDistribution_id
    {ι : Type*} {l : Filter ι} {μ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : TendstoInDistribution (fun _ : ι ↦ id) l id μ ν) {s : Set ℝ}
    (hs : ν (frontier s) = 0) :
    Tendsto (fun i ↦ μ i s) l (𝓝 (ν s)) := by
  have hs' : (Measure.map id ν) (frontier s) = 0 := by
    simpa using hs
  have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (E := s) h.tendsto hs'
  simpa using ht

private theorem gaussianReal_frontier_Icc_eq_zero
    {v : ℝ≥0} (hv : v ≠ 0) {L : ℝ} (hL : 0 ≤ L) :
    gaussianReal 0 v (frontier (Icc (-L) L)) = 0 := by
  haveI : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal (μ := 0) hv
  rw [frontier_Icc (neg_le_self hL)]
  exact ((finite_singleton L).insert (-L)).measure_zero _

private theorem gaussianReal_Icc_pos_PositiveLowerBound
    {v : ℝ≥0} (hv : v ≠ 0) {L : ℝ} (hL : 0 < L) :
    0 < gaussianReal 0 v (Icc (-L) L) := by
  letI : Measure.IsOpenPosMeasure (gaussianReal 0 v) :=
    (gaussianReal_absolutelyContinuous' 0 hv).isOpenPosMeasure
  refine ((Measure.measure_Ioo_pos (gaussianReal 0 v)).2 ?_).trans_le
    (measure_mono Ioo_subset_Icc_self)
  linarith

private theorem tendsto_Icc_of_tendstoInDistribution_gaussian
    {ι : Type*} {l : Filter ι} {μ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    {v : ℝ≥0} (hv : v ≠ 0) {L : ℝ} (hL : 0 < L)
    (h : TendstoInDistribution (fun _ : ι ↦ id) l id μ (gaussianReal 0 v)) :
    Tendsto (fun i ↦ μ i (Icc (-L) L)) l
      (𝓝 (gaussianReal 0 v (Icc (-L) L))) :=
  tendsto_measure_of_tendstoInDistribution_id h
    (gaussianReal_frontier_Icc_eq_zero hv hL.le)

private theorem eventually_ge_half_of_tendsto
    {ι : Type*} {l : Filter ι} {f : ι → ℝ≥0∞} {a : ℝ≥0∞}
    (h : Tendsto f l (𝓝 a)) (ha_pos : 0 < a) (ha_top : a ≠ ∞) :
    ∀ᶠ i in l, a / 2 ≤ f i := by
  have hhalf : a / 2 < a := ENNReal.half_lt_self ha_pos.ne' ha_top
  exact (h.eventually (eventually_gt_nhds hhalf)).mono fun _ hi ↦ hi.le

private theorem tendsto_prod_Icc_of_tendstoInDistribution_gaussian
    {κ ι : Type*} [Fintype κ] {l : Filter ι} {μ : κ → ι → Measure ℝ}
    [∀ k i, IsProbabilityMeasure (μ k i)] {v : κ → ℝ≥0}
    (hv : ∀ k, v k ≠ 0)
    (h : ∀ k, TendstoInDistribution (fun _ : ι ↦ id) l id (μ k)
      (gaussianReal 0 (v k))) {L : ℝ} (hL : 0 < L) :
    Tendsto
      (fun i ↦ ∏ k, μ k i (Icc (-L) L)) l
      (𝓝 (∏ k, gaussianReal 0 (v k) (Icc (-L) L))) := by
  apply ENNReal.tendsto_finsetProd_of_ne_top Finset.univ
  · intro k _
    exact tendsto_Icc_of_tendstoInDistribution_gaussian (hv k) hL (h k)
  · intro k _
    exact measure_ne_top _ _

private theorem exists_eventual_pos_lower_bound_prod_Icc_gaussian
    {κ ι : Type*} [Fintype κ] {l : Filter ι} {μ : κ → ι → Measure ℝ}
    [∀ k i, IsProbabilityMeasure (μ k i)] {v : κ → ℝ≥0}
    (hv : ∀ k, v k ≠ 0)
    (h : ∀ k, TendstoInDistribution (fun _ : ι ↦ id) l id (μ k)
      (gaussianReal 0 (v k))) {L : ℝ} (hL : 0 < L) :
    ∃ c : ℝ≥0∞, 0 < c ∧
      ∀ᶠ i in l, c ≤ ∏ k, μ k i (Icc (-L) L) := by
  let p := ∏ k, gaussianReal 0 (v k) (Icc (-L) L)
  have hp : 0 < p := by
    rw [pos_iff_ne_zero]
    dsimp only [p]
    rw [Finset.prod_ne_zero_iff]
    exact fun k _ ↦ (gaussianReal_Icc_pos_PositiveLowerBound (hv k) hL).ne'
  have hp_top : p ≠ ∞ := ENNReal.prod_ne_top fun k _ ↦ measure_ne_top _ _
  refine ⟨p / 2, ENNReal.div_pos hp.ne' (by norm_num), ?_⟩
  exact eventually_ge_half_of_tendsto
    (by simpa only [p] using
      tendsto_prod_Icc_of_tendstoInDistribution_gaussian hv h hL) hp hp_top

private theorem exists_eventual_pos_lower_bound_prod_Icc_iterated
    {κ : Type*} [Fintype κ] {h : κ → ℝ → ℝ}
    (hh_meas : ∀ k, Measurable (h k)) (hh_nonneg : ∀ k x, 0 ≤ h k x)
    (hh_bounded : ∀ k, Bornology.IsBounded (Set.range (h k)))
    (hh_mass : ∀ k, ∫ x, h k x ∂gaussianReal 0 1 = 1)
    (hh_barycenter : ∀ k, ∫ x, x * h k x ∂gaussianReal 0 1 = 0)
    {L : ℝ} (hL : 0 < L) :
    ∃ c : ℝ≥0∞, 0 < c ∧
      ∀ᶠ r in atTop, c ≤ ∏ k,
        ((gaussianReal 0 1).withDensity
          (fun x ↦ ENNReal.ofReal (iteratedNormalizedSelfConvolution (h k) r x)))
            (Icc (-L) L) := by
  let μ : κ → ℕ → Measure ℝ := fun k r ↦
    (gaussianReal 0 1).withDensity
      (fun x ↦ ENNReal.ofReal (iteratedNormalizedSelfConvolution (h k) r x))
  let v : κ → ℝ≥0 := fun k ↦ Var[id;
    (gaussianReal 0 1).withDensity (fun x ↦ ENNReal.ofReal (h k x))].toNNReal
  letI iteratedProb : ∀ k r, IsProbabilityMeasure (μ k r) := fun k r ↦ by
    dsimp only [μ]
    exact isProbabilityMeasure_iteratedNormalizedSelfConvolution
      (hh_meas k) (hh_nonneg k) (hh_bounded k) (hh_mass k) r
  have hv : ∀ k, v k ≠ 0 := fun k ↦ (Real.toNNReal_pos.mpr
    (variance_id_withDensity_ofReal_pos
      (hh_meas k) (hh_nonneg k) (hh_bounded k) (hh_mass k))).ne'
  have hclt : ∀ k, TendstoInDistribution (fun _ : ℕ ↦ id) atTop id (μ k)
      (gaussianReal 0 (v k)) := by
    intro k
    simpa only [μ, v] using
      (tendstoInDistribution_iteratedNormalizedSelfConvolution
        (hh_meas k) (hh_nonneg k) (hh_bounded k) (hh_mass k) (hh_barycenter k))
  simpa only [μ] using
    exists_eventual_pos_lower_bound_prod_Icc_gaussian hv hclt hL

private theorem integrable_iterated_factor
    {h : ℝ → ℝ} (hh_meas : Measurable h) (hh_nonneg : ∀ x, 0 ≤ h x)
    (hh_bounded : Bornology.IsBounded (Set.range h)) (r : ℕ) :
    Integrable (iteratedNormalizedSelfConvolution h r) (gaussianReal 0 1) := by
  have hbounded :=
    isBounded_range_iteratedNormalizedSelfConvolution hh_nonneg hh_bounded r
  obtain ⟨C, hC⟩ := hbounded.exists_norm_le
  have hint := (integrable_const (1 : ℝ) :
    Integrable (fun _ : ℝ ↦ (1 : ℝ)) (gaussianReal 0 1))
  have hmul := hint.bdd_mul
    (measurable_iteratedNormalizedSelfConvolution hh_meas r).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ hC _ ⟨x, rfl⟩)
  simpa using hmul

private theorem boxMeasure_toReal_eq_setIntegral_iterated
    {h : ℝ → ℝ} (hh_meas : Measurable h) (hh_nonneg : ∀ x, 0 ≤ h x)
    (hh_bounded : Bornology.IsBounded (Set.range h)) (r : ℕ) (L : ℝ) :
    (((gaussianReal 0 1).withDensity
        (fun x ↦ ENNReal.ofReal (iteratedNormalizedSelfConvolution h r x)))
      (Set.Icc (-L) L)).toReal =
      ∫ x in Set.Icc (-L) L,
        iteratedNormalizedSelfConvolution h r x ∂gaussianReal 0 1 := by
  rw [withDensity_apply _ measurableSet_Icc]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_iterated_factor hh_meas hh_nonneg hh_bounded r).integrableOn
    (Filter.Eventually.of_forall fun x ↦
      iteratedNormalizedSelfConvolution_nonneg hh_nonneg r x)]
  rw [ENNReal.toReal_ofReal]
  exact setIntegral_nonneg measurableSet_Icc fun x _ ↦
    iteratedNormalizedSelfConvolution_nonneg hh_nonneg r x

/-- The positive-definite Gaussian product integrals of all dyadic iterates have an eventual
strictly positive lower bound. -/
theorem exists_eventual_pos_lower_bound_integral_iteratedNormalizedSelfConvolution
    {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) (hR : R.PosDef)
    (h : Fin m → ℝ → ℝ) (hh_meas : ∀ i, Measurable (h i))
    (hh_nonneg : ∀ i x, 0 ≤ h i x)
    (hh_bounded : ∀ i, Bornology.IsBounded (Set.range (h i)))
    (hh_mass : ∀ i, ∫ x, h i x ∂gaussianReal 0 1 = 1)
    (hh_barycenter : ∀ i, ∫ x, x * h i x ∂gaussianReal 0 1 = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ r in atTop,
      c ≤ ∫ x, ∏ i, iteratedNormalizedSelfConvolution (h i) r (x i)
        ∂multivariateGaussian (0 : Coord m) R := by
  let L : ℝ := 1
  letI iteratedProb : ∀ i r, IsProbabilityMeasure
      ((gaussianReal 0 1).withDensity
        (fun x ↦ ENNReal.ofReal (iteratedNormalizedSelfConvolution (h i) r x))) :=
    fun i r ↦ isProbabilityMeasure_iteratedNormalizedSelfConvolution
      (hh_meas i) (hh_nonneg i) (hh_bounded i) (hh_mass i) r
  obtain ⟨a, ha, ha_le⟩ := exists_pos_le_gaussianDensityRatio_on_box hR L
  obtain ⟨b, hb, hb_eventually⟩ :=
    exists_eventual_pos_lower_bound_prod_Icc_iterated
      hh_meas hh_nonneg hh_bounded hh_mass hh_barycenter (L := L) (by norm_num [L])
  let d : ℝ≥0∞ := b ⊓ 1
  have hd_pos : 0 < d := by
    change 0 < b ⊓ 1
    rw [lt_inf_iff]
    exact ⟨hb, zero_lt_one⟩
  have hd_top : d ≠ ∞ := by
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (by simp [d])
  refine ⟨a * d.toReal, mul_pos ha (ENNReal.toReal_pos hd_pos.ne' hd_top), ?_⟩
  filter_upwards [hb_eventually] with r hr
  have hprod_top :
      (∏ i, ((gaussianReal 0 1).withDensity
        (fun x ↦ ENNReal.ofReal (iteratedNormalizedSelfConvolution (h i) r x)))
          (Set.Icc (-L) L)) ≠ ∞ :=
    ENNReal.prod_ne_top fun i _ ↦ measure_ne_top _ _
  have hd_real := ENNReal.toReal_mono hprod_top ((inf_le_left : d ≤ b).trans hr)
  rw [ENNReal.toReal_prod] at hd_real
  simp_rw [boxMeasure_toReal_eq_setIntegral_iterated
    (hh_meas _) (hh_nonneg _) (hh_bounded _)] at hd_real
  calc
    a * d.toReal ≤
        a * (∏ i, ∫ x in Set.Icc (-L) L,
          iteratedNormalizedSelfConvolution (h i) r x ∂gaussianReal 0 1) :=
      mul_le_mul_of_nonneg_left hd_real ha.le
    _ ≤ ∫ x, ∏ i, iteratedNormalizedSelfConvolution (h i) r (x i)
          ∂multivariateGaussian (0 : Coord m) R :=
      mul_prod_setIntegral_le_integral_of_le_gaussianDensityRatio_on_box
        hR L (fun i ↦ iteratedNormalizedSelfConvolution (h i) r)
        (fun i ↦ measurable_iteratedNormalizedSelfConvolution (hh_meas i) r)
        (fun i x ↦ iteratedNormalizedSelfConvolution_nonneg (hh_nonneg i) r x)
        (fun i ↦ isBounded_range_iteratedNormalizedSelfConvolution
          (hh_nonneg i) (hh_bounded i) r) ha.le ha_le

end WeakSimplex

end
end


-- ===== module Solutions.WSC.Product.CenteredProperty =====
section

/-!
# Centered Gaussian product property

This module fixes the generic real-valued interface between the product and adaptive branches.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace WeakSimplex

/-- A centered product inequality for bounded nonnegative log-concave factors under covariance
`R`. -/
def CenteredProductProperty {m : ℕ}
    (R : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ (f : Fin m → ℝ → ℝ),
    (∀ i, Measurable (f i)) →
    (∀ i x, 0 ≤ f i x) →
    (∀ i, Bornology.IsBounded (Set.range (f i))) →
    (∀ i, IsLogConcave (fun x ↦ ENNReal.ofReal (f i x))) →
    (∀ i, 0 < ∫ x, f i x ∂gaussianReal 0 1) →
    (∀ i, ∫ x, x * f i x ∂gaussianReal 0 1 = 0) →
    (∏ i, ∫ x, f i x ∂gaussianReal 0 1) ≤
      ∫ x, ∏ i, f i (x i) ∂multivariateGaussian 0 R

end WeakSimplex

end
end


-- ===== module Solutions.WSC.Core.QuadraticCoercivity =====
section

/-!
# Positive-definite quadratic coercivity

This module supplies positivity, symmetry, inverse-action, and coercivity lemmas for the project
quadratic form on finite-dimensional Euclidean coordinate spaces.
-/

noncomputable section

open scoped InnerProductSpace

namespace WeakSimplex

/-- A positive-semidefinite matrix has a nonnegative project quadratic form. -/
theorem qform_nonneg_of_posSemidef
    {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosSemidef) (x : Coord m) :
    0 ≤ qform A x := by
  rw [qform_eq_dotProduct]
  simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg (Coord.toFun x)

/-- A positive-definite matrix has a positive project quadratic form away from zero. -/
theorem qform_pos_of_posDef
    {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosDef) {x : Coord m} (hx : x ≠ 0) :
    0 < qform A x := by
  rw [qform_eq_dotProduct]
  apply hA.dotProduct_mulVec_pos
  intro h
  apply hx
  calc
    x = Coord.ofFun (Coord.toFun x) := (Coord.ofFun_toFun x).symm
    _ = Coord.ofFun 0 := congrArg Coord.ofFun h
    _ = 0 := rfl

/-- The project quadratic form is homogeneous of degree two in its vector argument. -/
theorem qform_smul
    {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (c : ℝ) (x : Coord m) :
    qform A (c • x) = c ^ 2 * qform A x := by
  simp only [qform, matrixMul, map_smul, real_inner_smul_left, real_inner_smul_right]
  ring

/-- Matrix action by a positive-definite real matrix is self-adjoint. -/
theorem inner_matrixMul_eq_of_posDef
    {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosDef) (x y : Coord m) :
    ⟪matrixMul A x, y⟫_ℝ = ⟪x, matrixMul A y⟫_ℝ := by
  rw [real_inner_comm]
  simp only [matrixMul, Matrix.inner_toEuclideanCLM]
  have hsymm : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  simpa only [hsymm.eq, Coord.toFun] using
    (Matrix.dotProduct_transpose_mulVec A (Coord.toFun x) (Coord.toFun y)).symm

/-- Applying a positive-definite matrix after its inverse is the identity. -/
theorem matrixMul_inv_right
    {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosDef) (x : Coord m) :
    matrixMul A (matrixMul A⁻¹ x) = x := by
  letI := hA.isUnit.invertible
  have h := map_mul (Matrix.toEuclideanCLM (𝕜 := ℝ)) A A⁻¹
  have hx := congrArg (fun T : Coord m →L[ℝ] Coord m ↦ T x) h
  simpa only [matrixMul, Matrix.mul_inv_of_invertible, map_one, one_apply_eq_self,
    mul_apply_eq_comp] using hx.symm

/-- Applying the inverse of a positive-definite matrix after the matrix is the identity. -/
theorem matrixMul_inv_left
    {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosDef) (x : Coord m) :
    matrixMul A⁻¹ (matrixMul A x) = x := by
  letI := hA.isUnit.invertible
  have h := map_mul (Matrix.toEuclideanCLM (𝕜 := ℝ)) A⁻¹ A
  have hx := congrArg (fun T : Coord m →L[ℝ] Coord m ↦ T x) h
  simpa only [matrixMul, Matrix.inv_mul_of_invertible, map_one, one_apply_eq_self,
    mul_apply_eq_comp] using hx.symm

/-- A positive-definite project quadratic form dominates a positive multiple of norm squared. -/
theorem posDef_quadratic_coercive
    {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosDef) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ x : Coord m, κ * ‖x‖ ^ 2 ≤ qform A x := by
  classical
  by_cases hm : m = 0
  · subst m
    refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
    have hx : x = 0 := Subsingleton.elim _ _
    simp [hx, qform]
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    let S : Set (Coord m) := Metric.sphere 0 1
    let q : Coord m → ℝ := fun x ↦
      ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫_ℝ
    have hScompact : IsCompact S := isCompact_sphere _ _
    have hSne : S.Nonempty := by
      let i : Fin m := ⟨0, hmpos⟩
      refine ⟨EuclideanSpace.single i 1, ?_⟩
      simp [S]
    have hcont : Continuous q :=
      continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous
    obtain ⟨y, hyS, hymin⟩ :=
      hScompact.exists_isMinOn hSne hcont.continuousOn
    refine ⟨q y, ?_, fun x ↦ ?_⟩
    · change 0 < qform A y
      apply qform_pos_of_posDef hA
      intro hy
      subst y
      simp [S] at hyS
    · by_cases hx : x = 0
      · subst x
        simp [q, qform]
      · have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
        let z : Coord m := ‖x‖⁻¹ • x
        have hzS : z ∈ S := by
          simp [S, z, norm_smul, hxnorm.ne']
        have hmin : q y ≤ q z := hymin hzS
        have hxz : ‖x‖ • z = x := by
          simp [z, smul_smul, hx]
        change q y * ‖x‖ ^ 2 ≤ q x
        calc
          q y * ‖x‖ ^ 2 ≤ q z * ‖x‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hmin (sq_nonneg ‖x‖)
          _ = q x := by
            rw [mul_comm]
            change ‖x‖ ^ 2 * qform A z = qform A x
            rw [← qform_smul, hxz]

end WeakSimplex

end
end


-- ===== module Solutions.WSC.LogConcavity.Indicators =====
section

/-!
# Indicator and Gaussian log-concavity

This module proves log-concavity for convex-set indicators and positive-semidefinite Gaussian
quadratic kernels.
-/

noncomputable section

open scoped ENNReal InnerProductSpace

namespace WeakSimplex

/-- The `ℝ≥0∞` indicator of a set. -/
def convexIndicator {E : Type*} (s : Set E) : E → ℝ≥0∞ :=
  s.indicator (fun _ ↦ 1)

/-- A measurable set has a measurable `ℝ≥0∞` indicator. -/
theorem measurable_convexIndicator
    {E : Type*} [MeasurableSpace E] {s : Set E}
    (hs : MeasurableSet s) : Measurable (convexIndicator s) := by
  exact measurable_const.indicator hs

/-- The indicator of a convex set is log-concave. -/
theorem isLogConcave_convexIndicator
    {E : Type*} [AddCommGroup E] [Module ℝ E] {s : Set E}
    (hs : Convex ℝ s) : IsLogConcave (convexIndicator s) := by
  intro t ht_pos ht_lt x y
  by_cases hx : x ∈ s
  · by_cases hy : y ∈ s
    · have hxy := hs.lineMap_mem hy hx ⟨ht_pos.le, ht_lt.le⟩
      rw [AffineMap.lineMap_apply_module] at hxy
      have hxy' : t • x + (1 - t) • y ∈ s := by
        simpa only [add_comm] using hxy
      simp [convexIndicator, hx, hy, hxy']
    · simp [convexIndicator, hx, hy, ENNReal.zero_rpow_of_pos (sub_pos.mpr ht_lt)]
  · simp [convexIndicator, hx, ENNReal.zero_rpow_of_pos ht_pos]

private theorem qform_convexCombination_identity
    {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (t : ℝ)
    (x y : Coord m) :
    qform A (t • x + (1 - t) • y) + t * (1 - t) * qform A (x - y) =
      t * qform A x + (1 - t) * qform A y := by
  simp only [qform, matrixMul, map_add, map_sub, map_smul, inner_add_left,
    inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right]
  ring

private theorem qform_convexCombination_le
    {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosSemidef)
    {t : ℝ} (ht_nonneg : 0 ≤ t) (ht_le : t ≤ 1) (x y : Coord m) :
    qform A (t • x + (1 - t) • y) ≤
      t * qform A x + (1 - t) * qform A y := by
  have hrem : 0 ≤ t * (1 - t) * qform A (x - y) :=
    mul_nonneg (mul_nonneg ht_nonneg (sub_nonneg.mpr ht_le))
      (qform_nonneg_of_posSemidef hA (x - y))
  nlinarith [qform_convexCombination_identity A t x y]

/-- The unnormalized Gaussian kernel associated with a quadratic form. -/
def gaussianQuadraticKernel {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (x : Coord m) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(qform A x) / 2))

/-- A Gaussian quadratic kernel is measurable. -/
theorem measurable_gaussianQuadraticKernel {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) :
    Measurable (gaussianQuadraticKernel A) := by
  have hq : Continuous (qform A) := by
    exact continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous
  exact (hq.neg.div_const 2).rexp.measurable.ennreal_ofReal

/-- A positive-semidefinite Gaussian quadratic kernel is log-concave. -/
theorem isLogConcave_gaussianQuadraticKernel
    {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosSemidef) :
    IsLogConcave (gaussianQuadraticKernel A) := by
  intro t ht_pos ht_lt x y
  rw [gaussianQuadraticKernel, gaussianQuadraticKernel, gaussianQuadraticKernel,
    ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
    ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.exp_pos _).le _),
    ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  nlinarith [qform_convexCombination_le hA ht_pos.le ht_lt.le x y]

end WeakSimplex

end
end


-- ===== module Solutions.WSC.Product.SymmetricRectangle =====
section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MatrixOrder Topology

namespace WeakSimplex

def symmetricRectangle {m : ℕ} (r : Fin m → ℝ) : Set (Coord m) :=
  {x | ∀ i, x i ∈ Set.Icc (-r i) (r i)}

private def symmetricRectanglePi {m : ℕ} (r : Fin m → ℝ) : Set (Fin m → ℝ) :=
  {x | ∀ i, x i ∈ Set.Icc (-r i) (r i)}

theorem measurableSet_symmetricRectangle {m : ℕ} (r : Fin m → ℝ) :
    MeasurableSet (symmetricRectangle r) := by
  rw [symmetricRectangle, Set.setOf_forall]
  refine MeasurableSet.iInter fun i ↦ ?_
  exact measurableSet_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).measurable

private theorem measurableSet_symmetricRectanglePi {m : ℕ} (r : Fin m → ℝ) :
    MeasurableSet (symmetricRectanglePi r) := by
  rw [symmetricRectanglePi, Set.setOf_forall]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Icc.preimage (measurable_pi_apply i)

private theorem convex_symmetricRectangle {m : ℕ} (r : Fin m → ℝ) :
    Convex ℝ (symmetricRectangle r) := by
  intro x hx y hy a b ha hb hab i
  have hi := (convex_Icc (-r i) (r i)) (hx i) (hy i) ha hb hab
  simpa using hi

private theorem convex_symmetricRectanglePi {m : ℕ} (r : Fin m → ℝ) :
    Convex ℝ (symmetricRectanglePi r) := by
  intro x hx y hy a b ha hb hab i
  have hi := (convex_Icc (-r i) (r i)) (hx i) (hy i) ha hb hab
  simpa using hi

private theorem neg_mem_symmetricRectanglePi_iff
    {m : ℕ} {r : Fin m → ℝ} {x : Fin m → ℝ} :
    -x ∈ symmetricRectanglePi r ↔ x ∈ symmetricRectanglePi r := by
  constructor <;> intro hx i <;> constructor
  · simpa using neg_le_neg (hx i).2
  · simpa using neg_le_neg (hx i).1
  · simpa using neg_le_neg (hx i).2
  · simpa using neg_le_neg (hx i).1

private theorem neg_mem_symmetricRectangle_iff {m : ℕ} {r : Fin m → ℝ} {x : Coord m} :
    -x ∈ symmetricRectangle r ↔ x ∈ symmetricRectangle r := by
  constructor
  · intro hx i
    constructor
    · have := (hx i).2
      simpa using (neg_le_neg this)
    · have := (hx i).1
      simpa using (neg_le_neg this)
  · intro hx i
    constructor
    · have := (hx i).2
      simpa using (neg_le_neg this)
    · have := (hx i).1
      simpa using (neg_le_neg this)

private def gaussianShiftCLM {k n : ℕ} (L : (Fin k → ℝ) →L[ℝ] (Fin n → ℝ))
    (b : Fin n → ℝ) : (ℝ × (Fin k → ℝ)) →L[ℝ] (Fin n → ℝ) :=
  L.comp (ContinuousLinearMap.snd ℝ ℝ (Fin k → ℝ)) +
    (ContinuousLinearMap.fst ℝ ℝ (Fin k → ℝ)).smulRight b

private theorem convexIndicator_neg_eq
    {n : ℕ} {C : Set (Fin n → ℝ)}
    (hC_neg : ∀ x, -x ∈ C ↔ x ∈ C) (x : Fin n → ℝ) :
    convexIndicator C (-x) = convexIndicator C x := by
  by_cases hx : x ∈ C
  · have hnx : -x ∈ C := (hC_neg x).2 hx
    simp [convexIndicator, hx, hnx]
  · have hnx : -x ∉ C := fun h ↦ hx ((hC_neg x).1 h)
    simp [convexIndicator, hx, hnx]

private def gaussianKernelOne_SymmetricRectangle (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(x ^ 2) / 2))

private theorem measurable_gaussianKernelOne : Measurable gaussianKernelOne_SymmetricRectangle := by
  exact ((continuous_id.pow 2).neg.div_const 2).rexp.measurable.ennreal_ofReal

private theorem isLogConcave_gaussianKernelOne_SymmetricRectangle : IsLogConcave gaussianKernelOne_SymmetricRectangle := by
  intro t ht_pos ht_lt x y
  rw [gaussianKernelOne_SymmetricRectangle, gaussianKernelOne_SymmetricRectangle, gaussianKernelOne_SymmetricRectangle,
    ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
    ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.exp_pos _).le _),
    ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  simp only [smul_eq_mul]
  have hrem : 0 ≤ t * (1 - t) * (x - y) ^ 2 :=
    mul_nonneg (mul_nonneg ht_pos.le (sub_nonneg.mpr ht_lt.le)) (sq_nonneg _)
  nlinarith

private theorem gaussianPDF_zero_one_eq_const_mul_kernel_SymmetricRectangle (x : ℝ) :
    gaussianPDF 0 1 x =
      ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ * gaussianKernelOne_SymmetricRectangle x := by
  rw [gaussianPDF, gaussianPDFReal_def, gaussianKernelOne_SymmetricRectangle]
  norm_num

private theorem isLogConcave_gaussianPDF_zero_one_SymmetricRectangle : IsLogConcave (gaussianPDF 0 1) := by
  have hEq : gaussianPDF 0 1 = fun x ↦
      ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ * gaussianKernelOne_SymmetricRectangle x := by
    funext x
    exact gaussianPDF_zero_one_eq_const_mul_kernel_SymmetricRectangle x
  rw [hEq]
  change IsLogConcave
    ((fun _ : ℝ ↦ ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹) * gaussianKernelOne_SymmetricRectangle)
  exact (isLogConcave_const (E := ℝ)
    (ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹)).mul isLogConcave_gaussianKernelOne_SymmetricRectangle

private theorem isLogConcave_finset_prod
    {ι E : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : Finset ι) {f : ι → E → ℝ≥0∞}
    (hf : ∀ i ∈ s, IsLogConcave (f i)) :
    IsLogConcave (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isLogConcave_const (E := E) 1)
  | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      change IsLogConcave (f i * fun x ↦ ∏ j ∈ s, f j x)
      exact (hf i (Finset.mem_insert_self i s)).mul
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem isLogConcave_piGaussianDensity {m : ℕ} :
    IsLogConcave (fun x : Fin m → ℝ ↦ ∏ i, gaussianPDF 0 1 (x i)) := by
  apply isLogConcave_finset_prod Finset.univ
  intro i hi t ht_pos ht_lt x y
  simpa using isLogConcave_gaussianPDF_zero_one_SymmetricRectangle ht_pos ht_lt (x i) (y i)

private def piGaussianDensity {m : ℕ} (x : Fin m → ℝ) : ℝ≥0∞ :=
  ∏ i, gaussianPDF 0 1 (x i)

private theorem measurable_piGaussianDensity {m : ℕ} :
    Measurable (piGaussianDensity (m := m)) := by
  exact Finset.measurable_prod _ fun i _ ↦
    (measurable_gaussianPDF 0 1).comp (measurable_pi_apply i)

private theorem isLogConcave_piGaussianDensity' {m : ℕ} :
    IsLogConcave (piGaussianDensity (m := m)) :=
  isLogConcave_piGaussianDensity

@[simp]
private theorem gaussianPDF_zero_one_neg (x : ℝ) : gaussianPDF 0 1 (-x) = gaussianPDF 0 1 x := by
  simp [gaussianPDF, gaussianPDFReal_def]

@[simp]
private theorem piGaussianDensity_neg {m : ℕ} (x : Fin m → ℝ) :
    piGaussianDensity (-x) = piGaussianDensity x := by
  simp [piGaussianDensity]

private def piGaussianShiftMass {k n : ℕ}
    (L : (Fin k → ℝ) →L[ℝ] (Fin n → ℝ))
    (C : Set (Fin n → ℝ)) (b : Fin n → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, convexIndicator C (L x + t • b) * piGaussianDensity x

private theorem measurable_isLogConcave_piGaussianShiftMass
    {k n : ℕ} (L : (Fin k → ℝ) →L[ℝ] (Fin n → ℝ))
    {C : Set (Fin n → ℝ)} (hC_meas : MeasurableSet C) (hC_conv : Convex ℝ C)
    (b : Fin n → ℝ) :
    Measurable (piGaussianShiftMass L C b) ∧ IsLogConcave (piGaussianShiftMass L C b) := by
  change Measurable (fun t ↦
      ∫⁻ x, convexIndicator C (L x + t • b) * piGaussianDensity x) ∧
    IsLogConcave (fun t ↦
      ∫⁻ x, convexIndicator C (L x + t • b) * piGaussianDensity x)
  let F : ℝ → (Fin k → ℝ) → ℝ≥0∞ := fun t x ↦
    convexIndicator C (L x + t • b) * piGaussianDensity x
  have hF_meas : Measurable (Function.uncurry F) :=
    ((measurable_convexIndicator hC_meas).comp (gaussianShiftCLM L b).measurable).mul
      (measurable_piGaussianDensity.comp measurable_snd)
  have hF_lc : IsLogConcave (fun p : ℝ × (Fin k → ℝ) ↦ F p.1 p.2) :=
    ((isLogConcave_convexIndicator hC_conv).comp_affineMap
      (gaussianShiftCLM L b).toLinearMap.toAffineMap).mul
        (isLogConcave_piGaussianDensity'.comp_affineMap
          (ContinuousLinearMap.snd ℝ ℝ (Fin k → ℝ)).toLinearMap.toAffineMap)
  simpa only [F] using measurable_isLogConcave_lintegral_right hF_meas hF_lc

private theorem piGaussianShiftMass_even
    {k n : ℕ} (L : (Fin k → ℝ) →L[ℝ] (Fin n → ℝ))
    {C : Set (Fin n → ℝ)} (hC_meas : MeasurableSet C)
    (hC_neg : ∀ x, -x ∈ C ↔ x ∈ C) (b : Fin n → ℝ) (t : ℝ) :
    piGaussianShiftMass L C b (-t) = piGaussianShiftMass L C b t := by
  let f : (Fin k → ℝ) → ℝ≥0∞ := fun x ↦
    convexIndicator C (L x + (-t) • b) * piGaussianDensity x
  have hf : Measurable f :=
    ((measurable_convexIndicator hC_meas).comp (L.measurable.add_const ((-t) • b))).mul
      measurable_piGaussianDensity
  have hneg := Measure.measurePreserving_neg (volume : Measure (Fin k → ℝ))
  change (∫⁻ x, f x) =
    ∫⁻ x, convexIndicator C (L x + t • b) * piGaussianDensity x
  calc
    (∫⁻ x, f x) = ∫⁻ x, f (-x) := (hneg.lintegral_comp hf).symm
    _ = ∫⁻ x, convexIndicator C (L x + t • b) * piGaussianDensity x := by
      apply lintegral_congr
      intro x
      have harg : L (-x) + (-t) • b = -(L x + t • b) := by simp [add_comm]
      simp only [f, harg, convexIndicator_neg_eq hC_neg, piGaussianDensity_neg]

private theorem piGaussianShiftMass_eq_measure
    {k n : ℕ} (L : (Fin k → ℝ) →L[ℝ] (Fin n → ℝ))
    {C : Set (Fin n → ℝ)} (hC_meas : MeasurableSet C)
    (b : Fin n → ℝ) (t : ℝ)
    (hpi : Measure.pi (fun _ : Fin k ↦ gaussianReal 0 1) =
      (volume : Measure (Fin k → ℝ)).withDensity piGaussianDensity) :
    piGaussianShiftMass L C b t =
      Measure.pi (fun _ : Fin k ↦ gaussianReal 0 1) {x | L x + t • b ∈ C} := by
  have hS : MeasurableSet {x | L x + t • b ∈ C} :=
    (L.measurable.add_const (t • b)) hC_meas
  rw [piGaussianShiftMass, hpi, withDensity_apply piGaussianDensity hS,
    ← lintegral_indicator hS]
  apply lintegral_congr
  intro x
  by_cases hx : L x + t • b ∈ C
  · simp [convexIndicator, hx]
  · simp [convexIndicator, hx]

private def regressionResidualCLM {n : ℕ} (R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Coord (n + 1) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    EuclideanSpace.proj (Fin.castSucc i) -
      R (Fin.castSucc i) (Fin.last n) • EuclideanSpace.proj (Fin.last n)

private def regressionSlope {n : ℕ}
    (R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Fin n → ℝ :=
  fun i ↦ R (Fin.castSucc i) (Fin.last n)

private def regressionLastCLM {n : ℕ} : Coord (n + 1) →L[ℝ] (Unit → ℝ) :=
  ContinuousLinearMap.pi fun _ ↦ EuclideanSpace.proj (Fin.last n)

private def firstFunCLM {n : ℕ} : Coord (n + 1) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ EuclideanSpace.proj (Fin.castSucc i)

private def firstCoordCLM {n : ℕ} : Coord (n + 1) →L[ℝ] Coord n :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp firstFunCLM

@[simp]
private theorem firstCoordCLM_apply {n : ℕ} (x : Coord (n + 1)) (i : Fin n) :
    firstCoordCLM x i = x (Fin.castSucc i) :=
  rfl

private theorem regression_reconstruct_first {n : ℕ}
    (R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (x : Coord (n + 1)) :
    regressionResidualCLM R x + x (Fin.last n) • regressionSlope R = firstFunCLM x := by
  ext i
  simp [regressionResidualCLM, regressionSlope, firstFunCLM]
  ring

private theorem mem_symmetricRectangle_succ_iff
    {n : ℕ} (R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (r : Fin (n + 1) → ℝ) (x : Coord (n + 1)) :
    x ∈ symmetricRectangle r ↔
      regressionResidualCLM R x + x (Fin.last n) • regressionSlope R ∈
          symmetricRectanglePi (fun i ↦ r (Fin.castSucc i)) ∧
        x (Fin.last n) ∈ Set.Icc (-r (Fin.last n)) (r (Fin.last n)) := by
  rw [regression_reconstruct_first]
  change (∀ i, x i ∈ Set.Icc (-r i) (r i)) ↔
    (∀ i : Fin n, x (Fin.castSucc i) ∈
      Set.Icc (-r (Fin.castSucc i)) (r (Fin.castSucc i))) ∧
      x (Fin.last n) ∈ Set.Icc (-r (Fin.last n)) (r (Fin.last n))
  exact Fin.forall_fin_succ'

private theorem map_firstCoord_multivariateGaussian_zero
    {n : ℕ} {R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hR : R.PosSemidef) :
    Measure.map firstCoordCLM (multivariateGaussian (0 : Coord (n + 1)) R) =
      multivariateGaussian (0 : Coord n) (R.submatrix Fin.castSucc Fin.castSucc) := by
  apply IsGaussian.ext
  · simp only [id_eq, integral_id_multivariateGaussian]
    rw [ContinuousLinearMap.integral_id_map, integral_id_multivariateGaussian]
    · simp
    · exact IsGaussian.integrable_id
        (μ := multivariateGaussian (0 : Coord (n + 1)) R)
  rw [← ContinuousLinearMap.toBilinForm_inj]
  refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    fun i j ↦ ?_
  rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
    covarianceBilin_apply_eq_cov, covariance_map]
  · have hi : (fun u ↦ inner ℝ ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis i) u) ∘
        firstCoordCLM = fun u : Coord (n + 1) ↦ u (Fin.castSucc i) := by
      ext u
      simp [PiLp.inner_apply]
    have hj : (fun u ↦ inner ℝ ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis j) u) ∘
        firstCoordCLM = fun u : Coord (n + 1) ↦ u (Fin.castSucc j) := by
      ext u
      simp [PiLp.inner_apply]
    rw [hi, hj, covariance_eval_multivariateGaussian hR,
      covarianceBilin_multivariateGaussian (hR.submatrix Fin.castSucc)]
    simp
  any_goals exact Measurable.aestronglyMeasurable (by fun_prop)
  · fun_prop
  · exact IsGaussian.memLp_two_id

private def multivariateGaussianSourceCLM {n : ℕ}
    (R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    (Fin (n + 1) → ℝ) →L[ℝ] Coord (n + 1) :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt R)).comp
    (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.toContinuousLinearMap

private def regressionSourceCLM {n : ℕ}
    (R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    (Fin (n + 1) → ℝ) →L[ℝ] (Fin n → ℝ) :=
  (regressionResidualCLM R).comp (multivariateGaussianSourceCLM R)

private theorem map_regressionResidual_multivariateGaussian_zero
    {n : ℕ} (R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Measure.map (regressionResidualCLM R)
      (multivariateGaussian (0 : Coord (n + 1)) R) =
    Measure.map (regressionSourceCLM R)
      (Measure.pi (fun _ : Fin (n + 1) ↦ gaussianReal 0 1)) := by
  rw [multivariateGaussian]
  simp only [zero_add]
  rw [← map_pi_eq_stdGaussian]
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1

private def regressionShiftMass {n : ℕ}
    (R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r : Fin n → ℝ) (t : ℝ) : ℝ≥0∞ :=
  (Measure.map (regressionResidualCLM R)
    (multivariateGaussian (0 : Coord (n + 1)) R))
      {y | y + t • regressionSlope R ∈ symmetricRectanglePi r}

private theorem regressionShiftMass_eq_piGaussianShiftMass
    {n : ℕ} (R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r : Fin n → ℝ)
    (t : ℝ)
    (hpi : Measure.pi (fun _ : Fin (n + 1) ↦ gaussianReal 0 1) =
      (volume : Measure (Fin (n + 1) → ℝ)).withDensity piGaussianDensity) :
    regressionShiftMass R r t =
      piGaussianShiftMass (regressionSourceCLM R) (symmetricRectanglePi r)
        (regressionSlope R) t := by
  have hS : MeasurableSet {y | y + t • regressionSlope R ∈ symmetricRectanglePi r} :=
    (measurable_id.add_const (t • regressionSlope R))
      (measurableSet_symmetricRectanglePi r)
  rw [regressionShiftMass, map_regressionResidual_multivariateGaussian_zero R,
    Measure.map_apply (regressionSourceCLM R).measurable hS]
  exact (piGaussianShiftMass_eq_measure (regressionSourceCLM R)
    (measurableSet_symmetricRectanglePi r) (regressionSlope R) t hpi).symm

private theorem measurable_isLogConcave_regressionShiftMass
    {n : ℕ} (R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r : Fin n → ℝ)
    (hpi : Measure.pi (fun _ : Fin (n + 1) ↦ gaussianReal 0 1) =
      (volume : Measure (Fin (n + 1) → ℝ)).withDensity piGaussianDensity) :
    Measurable (regressionShiftMass R r) ∧ IsLogConcave (regressionShiftMass R r) := by
  have heq : regressionShiftMass R r =
      piGaussianShiftMass (regressionSourceCLM R) (symmetricRectanglePi r)
        (regressionSlope R) := by
    funext t
    exact regressionShiftMass_eq_piGaussianShiftMass R r t hpi
  rw [heq]
  exact measurable_isLogConcave_piGaussianShiftMass (regressionSourceCLM R)
    (measurableSet_symmetricRectanglePi r) (convex_symmetricRectanglePi r)
    (regressionSlope R)

private theorem regressionShiftMass_even
    {n : ℕ} (R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (r : Fin n → ℝ)
    (hpi : Measure.pi (fun _ : Fin (n + 1) ↦ gaussianReal 0 1) =
      (volume : Measure (Fin (n + 1) → ℝ)).withDensity piGaussianDensity)
    (t : ℝ) : regressionShiftMass R r (-t) = regressionShiftMass R r t := by
  rw [regressionShiftMass_eq_piGaussianShiftMass R r (-t) hpi,
    regressionShiftMass_eq_piGaussianShiftMass R r t hpi]
  exact piGaussianShiftMass_even (regressionSourceCLM R)
    (measurableSet_symmetricRectanglePi r)
    (fun x ↦ neg_mem_symmetricRectanglePi_iff) (regressionSlope R) t

private theorem prod_shift_inter_eq_setLIntegral
    {n : ℕ} (ν : Measure (Fin n → ℝ)) [SFinite ν] (γ : Measure ℝ) [SFinite γ]
    {C : Set (Fin n → ℝ)} (hC : MeasurableSet C) (b : Fin n → ℝ)
    {A : Set ℝ} (hA : MeasurableSet A) :
    ν.prod γ {p | p.1 + p.2 • b ∈ C ∧ p.2 ∈ A} =
      ∫⁻ t in A, ν {y | y + t • b ∈ C} ∂γ := by
  have hshift : Measurable (fun p : (Fin n → ℝ) × ℝ ↦ p.1 + p.2 • b) := by
    fun_prop
  have hS : MeasurableSet {p : (Fin n → ℝ) × ℝ |
      p.1 + p.2 • b ∈ C ∧ p.2 ∈ A} :=
    (hC.preimage hshift).inter (hA.preimage measurable_snd)
  rw [Measure.prod_apply_symm hS, ← lintegral_indicator hA]
  apply lintegral_congr
  intro t
  by_cases ht : t ∈ A
  · rw [Set.indicator_of_mem ht]
    congr 1
    ext y
    simp [ht]
  · rw [Set.indicator_of_notMem ht]
    simp [ht]

private theorem regressionResidual_indep_last
    {n : ℕ} {R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hR : R.PosSemidef) (hdiag : ∀ i, R i i = 1) :
    IndepFun (regressionResidualCLM R) regressionLastCLM
      (multivariateGaussian (0 : Coord (n + 1)) R) := by
  let μ := multivariateGaussian (0 : Coord (n + 1)) R
  have hId : HasGaussianLaw (id : Coord (n + 1) → Coord (n + 1)) μ :=
    IsGaussian.hasGaussianLaw_id
  have hPair := hId.map ((regressionResidualCLM R).prod regressionLastCLM)
  apply hPair.indepFun_of_covariance_eval
  intro i j
  have hcoord (k : Fin (n + 1)) : MemLp (fun x : Coord (n + 1) ↦ x k) 2 μ := by
    simpa only [Function.comp_id, EuclideanSpace.coe_proj] using
      (hId.map (EuclideanSpace.proj k)).memLp_two
  change cov[
      (fun x : Coord (n + 1) ↦
        x (Fin.castSucc i) - R (Fin.castSucc i) (Fin.last n) * x (Fin.last n)),
      (fun x : Coord (n + 1) ↦ x (Fin.last n)); μ] = 0
  rw [covariance_fun_sub_left (hcoord _) ((hcoord _).const_mul _) (hcoord _),
    covariance_const_mul_left, covariance_eval_multivariateGaussian hR,
    covariance_eval_multivariateGaussian hR, hdiag]
  ring

private theorem regressionResidual_indep_lastScalar
    {n : ℕ} {R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hR : R.PosSemidef) (hdiag : ∀ i, R i i = 1) :
    IndepFun (regressionResidualCLM R) (fun x : Coord (n + 1) ↦ x (Fin.last n))
      (multivariateGaussian (0 : Coord (n + 1)) R) := by
  have h := (regressionResidual_indep_last hR hdiag).comp
    measurable_id (measurable_pi_apply ())
  simpa [Function.comp_def, regressionLastCLM] using h

private theorem map_last_multivariateGaussian_zero
    {n : ℕ} {R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hR : R.PosSemidef) (hdiag : ∀ i, R i i = 1) :
    Measure.map (fun x : Coord (n + 1) ↦ x (Fin.last n))
      (multivariateGaussian (0 : Coord (n + 1)) R) = gaussianReal 0 1 := by
  have h := (measurePreserving_eval_multivariateGaussian
    (μ := (0 : Coord (n + 1))) hR (i := Fin.last n)).map_eq
  simpa [hdiag] using h

private theorem map_regressionResidual_last_eq_prod
    {n : ℕ} {R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hR : R.PosSemidef) (hdiag : ∀ i, R i i = 1) :
    Measure.map
      (fun x : Coord (n + 1) ↦ (regressionResidualCLM R x, x (Fin.last n)))
      (multivariateGaussian (0 : Coord (n + 1)) R) =
    (Measure.map (regressionResidualCLM R)
      (multivariateGaussian (0 : Coord (n + 1)) R)).prod (gaussianReal 0 1) := by
  have h := (regressionResidual_indep_lastScalar hR hdiag).map_prod_eq_prod_map_map
    (regressionResidualCLM R).measurable.aemeasurable
    (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n)).measurable.aemeasurable
  have hlast : Measure.map (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n))
      (multivariateGaussian (0 : Coord (n + 1)) R) = gaussianReal 0 1 := by
    simpa only [EuclideanSpace.coe_proj] using
      map_last_multivariateGaussian_zero hR hdiag
  rw [hlast] at h
  simpa only [EuclideanSpace.coe_proj] using h

private theorem multivariateGaussian_symmetricRectangle_eq_setLIntegral_regressionShiftMass
    {n : ℕ} {R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hR : R.PosSemidef) (hdiag : ∀ i, R i i = 1) (r : Fin (n + 1) → ℝ) :
    multivariateGaussian (0 : Coord (n + 1)) R (symmetricRectangle r) =
      ∫⁻ t in Set.Icc (-r (Fin.last n)) (r (Fin.last n)),
        regressionShiftMass R (fun i ↦ r (Fin.castSucc i)) t ∂gaussianReal 0 1 := by
  let μ := multivariateGaussian (0 : Coord (n + 1)) R
  let ν := Measure.map (regressionResidualCLM R) μ
  let A := Set.Icc (-r (Fin.last n)) (r (Fin.last n))
  let C := symmetricRectanglePi (fun i : Fin n ↦ r (Fin.castSucc i))
  let S : Set ((Fin n → ℝ) × ℝ) :=
    {p | p.1 + p.2 • regressionSlope R ∈ C ∧ p.2 ∈ A}
  let J : Coord (n + 1) → (Fin n → ℝ) × ℝ := fun x ↦
    (regressionResidualCLM R x, x (Fin.last n))
  have hJ : Measurable J := by
    exact (regressionResidualCLM R).measurable.prodMk
      (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n)).measurable
  have hS : MeasurableSet S := by
    exact ((measurableSet_symmetricRectanglePi _).preimage (by fun_prop)).inter
      (measurableSet_Icc.preimage measurable_snd)
  have hpre : J ⁻¹' S = symmetricRectangle r := by
    ext x
    simpa only [J, S, C, A, Set.mem_preimage, Set.mem_setOf_eq] using
      (mem_symmetricRectangle_succ_iff R r x).symm
  calc
    μ (symmetricRectangle r) = μ (J ⁻¹' S) := by rw [hpre]
    _ = Measure.map J μ S := (Measure.map_apply hJ hS).symm
    _ = ν.prod (gaussianReal 0 1) S := by
      simpa only [μ, ν, J] using congrArg
        (fun m : Measure ((Fin n → ℝ) × ℝ) ↦ m S)
        (map_regressionResidual_last_eq_prod hR hdiag)
    _ = ∫⁻ t in A, ν {y | y + t • regressionSlope R ∈ C} ∂gaussianReal 0 1 := by
      exact prod_shift_inter_eq_setLIntegral ν (gaussianReal 0 1)
        (measurableSet_symmetricRectanglePi _) (regressionSlope R) measurableSet_Icc
    _ = ∫⁻ t in Set.Icc (-r (Fin.last n)) (r (Fin.last n)),
        regressionShiftMass R (fun i ↦ r (Fin.castSucc i)) t ∂gaussianReal 0 1 := by
      rfl

private theorem lintegral_regressionShiftMass_eq_marginal_symmetricRectangle
    {n : ℕ} {R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hR : R.PosSemidef) (hdiag : ∀ i, R i i = 1) (r : Fin n → ℝ) :
    (∫⁻ t, regressionShiftMass R r t ∂gaussianReal 0 1) =
      multivariateGaussian (0 : Coord n) (R.submatrix Fin.castSucc Fin.castSucc)
        (symmetricRectangle r) := by
  let μ := multivariateGaussian (0 : Coord (n + 1)) R
  let ν := Measure.map (regressionResidualCLM R) μ
  let C := symmetricRectanglePi r
  let S : Set ((Fin n → ℝ) × ℝ) :=
    {p | p.1 + p.2 • regressionSlope R ∈ C}
  let J : Coord (n + 1) → (Fin n → ℝ) × ℝ := fun x ↦
    (regressionResidualCLM R x, x (Fin.last n))
  have hJ : Measurable J := by
    exact (regressionResidualCLM R).measurable.prodMk
      (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n)).measurable
  have hS : MeasurableSet S := by
    exact (measurableSet_symmetricRectanglePi _).preimage (by fun_prop)
  have hpre : J ⁻¹' S = firstCoordCLM ⁻¹' symmetricRectangle r := by
    ext x
    change regressionResidualCLM R x + x (Fin.last n) • regressionSlope R ∈
        symmetricRectanglePi r ↔ firstCoordCLM x ∈ symmetricRectangle r
    rw [regression_reconstruct_first]
    rfl
  have hSuniv :
      {p : (Fin n → ℝ) × ℝ |
          p.1 + p.2 • regressionSlope R ∈ C ∧ p.2 ∈ Set.univ} = S := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_univ, and_true, S]
  calc
    (∫⁻ t, regressionShiftMass R r t ∂gaussianReal 0 1) =
        ∫⁻ t in Set.univ, ν {y | y + t • regressionSlope R ∈ C}
          ∂gaussianReal 0 1 := by
      simp only [Measure.restrict_univ, regressionShiftMass, ν, μ, C]
    _ = ν.prod (gaussianReal 0 1)
        {p | p.1 + p.2 • regressionSlope R ∈ C ∧ p.2 ∈ Set.univ} := by
      exact (prod_shift_inter_eq_setLIntegral ν (gaussianReal 0 1)
        (measurableSet_symmetricRectanglePi _) (regressionSlope R)
        MeasurableSet.univ).symm
    _ = ν.prod (gaussianReal 0 1) S := by rw [hSuniv]
    _ = Measure.map J μ S := by
      simpa only [μ, ν, J] using congrArg
        (fun m : Measure ((Fin n → ℝ) × ℝ) ↦ m S)
        (map_regressionResidual_last_eq_prod hR hdiag).symm
    _ = μ (J ⁻¹' S) := Measure.map_apply hJ hS
    _ = μ (firstCoordCLM ⁻¹' symmetricRectangle r) := by rw [hpre]
    _ = Measure.map firstCoordCLM μ (symmetricRectangle r) :=
      (Measure.map_apply firstCoordCLM.measurable
        (measurableSet_symmetricRectangle r)).symm
    _ = multivariateGaussian (0 : Coord n)
        (R.submatrix Fin.castSucc Fin.castSucc) (symmetricRectangle r) := by
      simpa only [μ] using congrArg
        (fun m : Measure (Coord n) ↦ m (symmetricRectangle r))
        (map_firstCoord_multivariateGaussian_zero hR)

private theorem measure_mul_lintegral_le_setLIntegral_of_threshold
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {A : Set α} (hA : MeasurableSet A) {q : α → ℝ≥0∞} (hq : Measurable q)
    {c : ℝ≥0∞} (hinside : ∀ x ∈ A, c ≤ q x)
    (houtside : ∀ x ∉ A, q x ≤ c) :
    μ A * (∫⁻ x, q x ∂μ) ≤ ∫⁻ x in A, q x ∂μ := by
  have hI : c * μ A ≤ ∫⁻ x in A, q x ∂μ := by
    simpa using setLIntegral_mono hq hinside
  have hJ : (∫⁻ x in Aᶜ, q x ∂μ) ≤ c * μ Aᶜ := by
    simpa using setLIntegral_mono measurable_const
      (fun x hx ↦ houtside x (by simpa using hx))
  rw [← lintegral_add_compl q hA]
  calc
    μ A * ((∫⁻ x in A, q x ∂μ) + ∫⁻ x in Aᶜ, q x ∂μ) =
        μ A * (∫⁻ x in A, q x ∂μ) + μ A * (∫⁻ x in Aᶜ, q x ∂μ) :=
      mul_add _ _ _
    _ ≤ μ A * (∫⁻ x in A, q x ∂μ) + μ A * (c * μ Aᶜ) := by
      gcongr
    _ = μ A * (∫⁻ x in A, q x ∂μ) + (c * μ A) * μ Aᶜ := by
      ac_rfl
    _ ≤ μ A * (∫⁻ x in A, q x ∂μ) + (∫⁻ x in A, q x ∂μ) * μ Aᶜ := by
      gcongr
    _ = (∫⁻ x in A, q x ∂μ) * (μ A + μ Aᶜ) := by
      rw [mul_add]
      ac_rfl
    _ = ∫⁻ x in A, q x ∂μ := by
      rw [measure_add_measure_compl hA, measure_univ, mul_one]

private theorem IsLogConcave.antitoneOn_nonneg_of_even
    {q : ℝ → ℝ≥0∞} (hq : IsLogConcave q) (heven : ∀ x, q (-x) = q x) :
    AntitoneOn q (Set.Ici 0) := by
  intro x hx y hy hxy
  by_cases hxy' : x = y
  · simp [hxy']
  have hxy_strict : x < y := lt_of_le_of_ne hxy hxy'
  have hy_pos : 0 < y := lt_of_le_of_lt hx hxy_strict
  let a : ℝ := (1 + x / y) / 2
  have hratio_nonneg : 0 ≤ x / y := div_nonneg hx hy_pos.le
  have hratio_lt : x / y < 1 := (div_lt_one hy_pos).mpr hxy_strict
  have ha_pos : 0 < a := by
    dsimp [a]
    linarith
  have ha_lt : a < 1 := by
    dsimp [a]
    linarith
  have hcomb : a • y + (1 - a) • (-y) = x := by
    dsimp [a]
    field_simp [ne_of_gt hy_pos]
    all_goals ring
  have h := hq ha_pos ha_lt y (-y)
  rw [heven] at h
  have hpow : q y ^ a * q y ^ (1 - a) = q y := by
    rw [← ENNReal.rpow_add_of_nonneg a (1 - a) ha_pos.le (sub_nonneg.mpr ha_lt.le)]
    norm_num
  rw [hpow, hcomb] at h
  exact h

private theorem measure_Icc_mul_lintegral_le_setLIntegral_of_even_logConcave
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {q : ℝ → ℝ≥0∞}
    (hq_meas : Measurable q) (hq_lc : IsLogConcave q)
    (hq_even : ∀ x, q (-x) = q x) {r : ℝ} (hr : 0 ≤ r) :
    μ (Set.Icc (-r) r) * (∫⁻ x, q x ∂μ) ≤
      ∫⁻ x in Set.Icc (-r) r, q x ∂μ := by
  have hanti := hq_lc.antitoneOn_nonneg_of_even hq_even
  have habs (x : ℝ) : q |x| = q x := by
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos (le_of_not_ge hx), hq_even]
  apply measure_mul_lintegral_le_setLIntegral_of_threshold μ measurableSet_Icc hq_meas
    (c := q r)
  · intro x hx
    rw [← habs x]
    exact hanti (abs_nonneg x) hr ((abs_le).2 hx)
  · intro x hx
    rw [← habs x]
    have hnot : ¬ |x| ≤ r := fun h ↦ hx ((abs_le).1 h)
    exact hanti hr (abs_nonneg x) (lt_of_not_ge hnot).le

private theorem symmetricRectangle_step
    {n : ℕ} {R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hR : R.PosSemidef) (hdiag : ∀ i, R i i = 1)
    (r : Fin (n + 1) → ℝ) (hrlast : 0 ≤ r (Fin.last n))
    (hpi : Measure.pi (fun _ : Fin (n + 1) ↦ gaussianReal 0 1) =
      (volume : Measure (Fin (n + 1) → ℝ)).withDensity piGaussianDensity) :
    gaussianReal 0 1 (Set.Icc (-r (Fin.last n)) (r (Fin.last n))) *
        multivariateGaussian (0 : Coord n) (R.submatrix Fin.castSucc Fin.castSucc)
          (symmetricRectangle (fun i ↦ r (Fin.castSucc i))) ≤
      multivariateGaussian (0 : Coord (n + 1)) R (symmetricRectangle r) := by
  let q := regressionShiftMass R (fun i ↦ r (Fin.castSucc i))
  have hq := measurable_isLogConcave_regressionShiftMass R
    (fun i ↦ r (Fin.castSucc i)) hpi
  have hineq := measure_Icc_mul_lintegral_le_setLIntegral_of_even_logConcave
    (gaussianReal 0 1) hq.1 hq.2
      (regressionShiftMass_even R (fun i ↦ r (Fin.castSucc i)) hpi) hrlast
  change gaussianReal 0 1 (Set.Icc (-r (Fin.last n)) (r (Fin.last n))) *
      (∫⁻ t, q t ∂gaussianReal 0 1) ≤
        ∫⁻ t in Set.Icc (-r (Fin.last n)) (r (Fin.last n)),
          q t ∂gaussianReal 0 1 at hineq
  rw [lintegral_regressionShiftMass_eq_marginal_symmetricRectangle hR hdiag] at hineq
  rw [← multivariateGaussian_symmetricRectangle_eq_setLIntegral_regressionShiftMass
    hR hdiag r] at hineq
  exact hineq

private theorem symmetricRectangle_ge_iid_conditional
    (hpi : ∀ k : ℕ, Measure.pi (fun _ : Fin k ↦ gaussianReal 0 1) =
      (volume : Measure (Fin k → ℝ)).withDensity piGaussianDensity)
    {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) (hR : R.PosSemidef)
    (hdiag : ∀ i, R i i = 1) (r : Fin m → ℝ) (hr : ∀ i, 0 ≤ r i) :
    (∏ i, gaussianReal 0 1 (Set.Icc (-r i) (r i))) ≤
      multivariateGaussian (0 : Coord m) R (symmetricRectangle r) := by
  induction m with
  | zero =>
      have hrect : symmetricRectangle r = Set.univ := by
        ext x
        simp [symmetricRectangle]
      rw [hrect, measure_univ]
      simp
  | succ n ih =>
      let R' := R.submatrix Fin.castSucc Fin.castSucc
      let r' : Fin n → ℝ := fun i ↦ r (Fin.castSucc i)
      have hR' : R'.PosSemidef := hR.submatrix Fin.castSucc
      have hdiag' : ∀ i, R' i i = 1 := fun i ↦ hdiag (Fin.castSucc i)
      have hr' : ∀ i, 0 ≤ r' i := fun i ↦ hr (Fin.castSucc i)
      have hind := ih R' hR' hdiag' r' hr'
      have hstep := symmetricRectangle_step hR hdiag r
        (hr (Fin.last n)) (hpi (n + 1))
      rw [Fin.prod_univ_castSucc]
      calc
        (∏ i : Fin n, gaussianReal 0 1 (Set.Icc (-r (Fin.castSucc i))
              (r (Fin.castSucc i)))) *
            gaussianReal 0 1 (Set.Icc (-r (Fin.last n)) (r (Fin.last n))) =
            gaussianReal 0 1 (Set.Icc (-r (Fin.last n)) (r (Fin.last n))) *
              (∏ i : Fin n, gaussianReal 0 1
                (Set.Icc (-r' i) (r' i))) := by
          simp only [r']
          ac_rfl
        _ ≤ gaussianReal 0 1 (Set.Icc (-r (Fin.last n)) (r (Fin.last n))) *
              multivariateGaussian (0 : Coord n) R' (symmetricRectangle r') :=
          by gcongr
        _ ≤ multivariateGaussian (0 : Coord (n + 1)) R
              (symmetricRectangle r) := by
          simpa only [R', r'] using hstep

/-- The symmetric rectangle comparison for an arbitrary correlation matrix. -/
theorem symmetricRectangle_ge_iid
    {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) (hR : IsCorrelation R)
    (r : Fin m → ℝ) (hr : ∀ i, 0 ≤ r i) :
    (∏ i, gaussianReal 0 1 (Set.Icc (-r i) (r i))) ≤
      multivariateGaussian (0 : Coord m) R (symmetricRectangle r) := by
  apply symmetricRectangle_ge_iid_conditional
    (fun k ↦ ?_) R hR.1 hR.2 r hr
  change Measure.pi (fun _ : Fin k ↦ gaussianReal 0 1) =
    (volume : Measure (Fin k → ℝ)).withDensity
      (fun x ↦ ∏ i, gaussianPDF 0 1 (x i))
  exact WeakSimplex.Vendor.StatLean.AsymptoticStatistics.pi_gaussianReal_eq_withDensity

theorem symmetricRectangle_ge_iid_of_posDef
    {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) (hR : R.PosDef)
    (hdiag : ∀ i, R i i = 1) (r : Fin m → ℝ) (hr : ∀ i, 0 ≤ r i) :
    (∏ i, gaussianReal 0 1 (Set.Icc (-r i) (r i))) ≤
      multivariateGaussian (0 : Coord m) R (symmetricRectangle r) := by
  exact symmetricRectangle_ge_iid R ⟨hR.posSemidef, hdiag⟩ r hr

private theorem tendsto_measure_Iic_atBot_of_probability
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Tendsto (fun x ↦ μ (Iic x)) atBot (𝓝 0) := by
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_cdf_atBot μ)
  simp only [Function.comp_def, ENNReal.ofReal_zero] at h
  change Tendsto (fun x ↦ ENNReal.ofReal (cdf μ x)) atBot (𝓝 0) at h
  simpa only [ofReal_cdf] using h

private theorem gaussianReal_Icc_pos_SymmetricRectangle {r : ℝ} (hr : 0 < r) :
    0 < gaussianReal 0 1 (Icc (-r) r) := by
  letI : Measure.IsOpenPosMeasure (gaussianReal 0 1) :=
    (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : NNReal) ≠ 0)).isOpenPosMeasure
  refine ((Measure.measure_Ioo_pos (gaussianReal 0 1)).2 ?_).trans_le
    (measure_mono Ioo_subset_Icc_self)
  linarith

private theorem measure_Icc_mul_lintegral_lt_setLIntegral_of_antitone
    {q : ℝ → ℝ≥0∞} (hq_meas : Measurable q)
    (hanti : AntitoneOn q (Ici 0)) (hq_even : ∀ x, q (-x) = q x)
    {rad : ℝ} (hrad : 0 < rad)
    (hfinite : (∫⁻ x, q x ∂gaussianReal 0 1) ≠ ∞)
    (hpositive : 0 < ∫⁻ x, q x ∂gaussianReal 0 1)
    (htend : Tendsto q atTop (𝓝 0)) :
    gaussianReal 0 1 (Icc (-rad) rad) * (∫⁻ x, q x ∂gaussianReal 0 1) <
      ∫⁻ x in Icc (-rad) rad, q x ∂gaussianReal 0 1 := by
  let μ := gaussianReal 0 1
  let A := Icc (-rad) rad
  let c := q rad
  letI : Measure.IsOpenPosMeasure μ :=
    (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : NNReal) ≠ 0)).isOpenPosMeasure
  have hA : MeasurableSet A := measurableSet_Icc
  have hAc : MeasurableSet Aᶜ := hA.compl
  have hApos : 0 < μ A := by
    refine ((Measure.measure_Ioo_pos μ).2 ?_).trans_le (measure_mono Ioo_subset_Icc_self)
    linarith
  have hAcpos : 0 < μ Aᶜ := by
    have hsub : Ioo (rad + 1) (rad + 2) ⊆ Aᶜ := by
      intro x hx hxa
      exact (not_lt_of_ge hxa.2) (lt_trans (by linarith) hx.1)
    exact ((Measure.measure_Ioo_pos μ).2 (by linarith)).trans_le (measure_mono hsub)
  have hAlt : μ A < 1 := by
    have hAle : μ A ≤ 1 := by
      simpa using measure_mono (μ := μ) (Set.subset_univ A)
    exact lt_of_le_of_ne hAle fun hEq ↦
      hAcpos.ne' ((prob_compl_eq_zero_iff hA).2 hEq)
  have habs (x : ℝ) : q |x| = q x := by
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos (le_of_not_ge hx), hq_even]
  have hinside : ∀ x ∈ A, c ≤ q x := by
    intro x hx
    rw [← habs x]
    exact hanti (abs_nonneg x) hrad.le ((abs_le).2 hx)
  have houtside : ∀ x ∉ A, q x ≤ c := by
    intro x hx
    rw [← habs x]
    have hnot : ¬ |x| ≤ rad := fun h ↦ hx ((abs_le).1 h)
    exact hanti hrad.le (abs_nonneg x) (lt_of_not_ge hnot).le
  have hI : c * μ A ≤ ∫⁻ x in A, q x ∂μ := by
    simpa using setLIntegral_mono hq_meas hinside
  have hIlt : (∫⁻ x in A, q x ∂μ) < ∞ :=
    lt_of_le_of_lt (setLIntegral_le_lintegral A q) (lt_top_iff_ne_top.2 hfinite)
  by_cases hc : c = 0
  · have hJzero : (∫⁻ x in Aᶜ, q x ∂μ) = 0 := by
      apply setLIntegral_eq_zero hAc
      intro x hx
      exact le_antisymm (by simpa [hc] using houtside x (by simpa using hx)) bot_le
    have hsplit :
        (∫⁻ x in A, q x ∂μ) + ∫⁻ x in Aᶜ, q x ∂μ = ∫⁻ x, q x ∂μ :=
      lintegral_add_compl q hA
    have hIpos : 0 < ∫⁻ x in A, q x ∂μ := by
      rw [← hsplit, hJzero, add_zero] at hpositive
      exact hpositive
    calc
      μ A * (∫⁻ x, q x ∂μ) = μ A * (∫⁻ x in A, q x ∂μ) := by
        rw [← hsplit, hJzero, add_zero]
      _ < ∫⁻ x in A, q x ∂μ := by
        simpa using ENNReal.mul_lt_mul_left hIpos.ne' hIlt.ne hAlt
  · have hcpos : 0 < c := bot_lt_iff_ne_bot.2 hc
    obtain ⟨b, hqb, hrb⟩ : ∃ b : ℝ, q b < c ∧ rad < b :=
      (htend.eventually (eventually_lt_nhds hcpos) |>.and
        (eventually_gt_atTop rad)).exists
    let B := Ioo b (b + 1)
    have hBsub : B ⊆ Aᶜ := by
      intro x hx hxa
      exact (not_lt_of_ge hxa.2) (hrb.trans hx.1)
    have hBpos : (μ.restrict Aᶜ) B ≠ 0 := by
      rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.2 hBsub]
      exact ((Measure.measure_Ioo_pos μ).2 (by linarith)).ne'
    have hJlt : (∫⁻ x in Aᶜ, q x ∂μ) < c * μ Aᶜ := by
      have hJfinite : (∫⁻ x, q x ∂μ.restrict Aᶜ) ≠ ∞ :=
        (lt_of_le_of_lt (setLIntegral_le_lintegral Aᶜ q)
          (lt_top_iff_ne_top.2 hfinite)).ne
      have hle : q ≤ᵐ[μ.restrict Aᶜ] fun _ ↦ c := by
        filter_upwards [ae_restrict_mem hAc] with x hx
        exact houtside x (by simpa using hx)
      have hstrict : ∀ᵐ x ∂μ.restrict Aᶜ, x ∈ B → q x < c := by
        filter_upwards with x
        intro hx
        change b < x ∧ x < b + 1 at hx
        exact lt_of_le_of_lt
          (hanti (by simp only [mem_Ici]; linarith)
            (by simp only [mem_Ici]; linarith) hx.1.le) hqb
      have h := lintegral_strict_mono_of_ae_le_of_ae_lt_on
        (μ := μ.restrict Aᶜ) measurable_const.aemeasurable hJfinite hle hBpos hstrict
      simpa [lintegral_const, Measure.restrict_apply] using h
    have hmul :
        μ A * (∫⁻ x in Aᶜ, q x ∂μ) < μ A * (c * μ Aᶜ) :=
      ENNReal.mul_lt_mul_right hApos.ne' (measure_ne_top μ A) hJlt
    have hsplit :
        (∫⁻ x in A, q x ∂μ) + ∫⁻ x in Aᶜ, q x ∂μ = ∫⁻ x, q x ∂μ :=
      lintegral_add_compl q hA
    calc
      μ A * (∫⁻ x, q x ∂μ) =
          μ A * ((∫⁻ x in A, q x ∂μ) + ∫⁻ x in Aᶜ, q x ∂μ) := by rw [hsplit]
      _ = μ A * (∫⁻ x in A, q x ∂μ) +
          μ A * (∫⁻ x in Aᶜ, q x ∂μ) := mul_add _ _ _
      _ < μ A * (∫⁻ x in A, q x ∂μ) + μ A * (c * μ Aᶜ) :=
        ENNReal.add_lt_add_left
          (ENNReal.mul_ne_top (measure_ne_top μ A) hIlt.ne) hmul
      _ = μ A * (∫⁻ x in A, q x ∂μ) + (c * μ A) * μ Aᶜ := by ac_rfl
      _ ≤ μ A * (∫⁻ x in A, q x ∂μ) +
          (∫⁻ x in A, q x ∂μ) * μ Aᶜ := by gcongr
      _ = (∫⁻ x in A, q x ∂μ) * (μ A + μ Aᶜ) := by
        rw [mul_add]
        ac_rfl
      _ = ∫⁻ x in A, q x ∂μ := by
        rw [measure_add_measure_compl hA, measure_univ, mul_one]

private theorem regressionShiftMass_comp_tendsto_atTop_of_mul_slope_pos
    {n : ℕ} (R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (rad : Fin n → ℝ)
    (j : Fin n) (e : ℝ) (he : 0 < e * regressionSlope R j) :
    Tendsto (fun t ↦ regressionShiftMass R rad (e * t)) atTop (𝓝 0) := by
  let ν := Measure.map (regressionResidualCLM R)
    (multivariateGaussian (0 : Coord (n + 1)) R)
  let p : (Fin n → ℝ) → ℝ := fun y ↦ y j
  let η := Measure.map p ν
  letI : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_map (regressionResidualCLM R).measurable.aemeasurable
  letI : IsProbabilityMeasure η :=
    Measure.isProbabilityMeasure_map (measurable_pi_apply j).aemeasurable
  have harg :
      Tendsto (fun t : ℝ ↦ rad j - t * (e * regressionSlope R j)) atTop atBot := by
    rw [tendsto_atBot]
    intro z
    filter_upwards [eventually_ge_atTop
      ((rad j - z) / (e * regressionSlope R j))] with t ht
    have hmul := mul_le_mul_of_nonneg_right ht he.le
    rw [div_mul_cancel₀ _ he.ne'] at hmul
    linarith
  have hbound :
      Tendsto (fun t : ℝ ↦ η (Iic (rad j - t * (e * regressionSlope R j))))
        atTop (𝓝 0) :=
    (tendsto_measure_Iic_atBot_of_probability η).comp harg
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
  · exact Filter.Eventually.of_forall fun _ ↦ bot_le
  · filter_upwards with t
    rw [regressionShiftMass,
      Measure.map_apply (measurable_pi_apply j) measurableSet_Iic]
    apply measure_mono
    intro y hy
    change y j ≤ rad j - t * (e * regressionSlope R j)
    have hj := hy j
    change y j + (e * t) * regressionSlope R j ∈ Icc (-rad j) (rad j) at hj
    nlinarith [hj.2]

private theorem regressionShiftMass_tendsto_atTop_of_slope_ne_zero
    {n : ℕ} (R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (rad : Fin n → ℝ)
    (hpi : Measure.pi (fun _ : Fin (n + 1) ↦ gaussianReal 0 1) =
      (volume : Measure (Fin (n + 1) → ℝ)).withDensity piGaussianDensity)
    (hslope : regressionSlope R ≠ 0) :
    Tendsto (regressionShiftMass R rad) atTop (𝓝 0) := by
  obtain ⟨j, hj⟩ : ∃ j, regressionSlope R j ≠ 0 := by
    by_contra h
    apply hslope
    funext j
    by_contra hj
    exact h ⟨j, hj⟩
  by_cases hjpos : 0 < regressionSlope R j
  · simpa using regressionShiftMass_comp_tendsto_atTop_of_mul_slope_pos
      R rad j 1 (by simpa using hjpos)
  · have hjneg : regressionSlope R j < 0 :=
      lt_of_le_of_ne (le_of_not_gt hjpos) hj
    have ht := regressionShiftMass_comp_tendsto_atTop_of_mul_slope_pos
      R rad j (-1) (by nlinarith)
    have heq :
        (fun t ↦ regressionShiftMass R rad ((-1 : ℝ) * t)) =
          regressionShiftMass R rad := by
      funext t
      simpa using regressionShiftMass_even R rad hpi t
    rw [heq] at ht
    exact ht

private theorem eq_one_of_submatrix_eq_one_of_regressionSlope_eq_zero
    {n : ℕ} {R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hR : IsCorrelation R)
    (hsub : R.submatrix Fin.castSucc Fin.castSucc = 1)
    (hslope : regressionSlope R = 0) :
    R = 1 := by
  have hsymm : R.IsSymm := Matrix.isHermitian_iff_isSymm.mp hR.1.isHermitian
  have hcol (i : Fin n) : R (Fin.castSucc i) (Fin.last n) = 0 := by
    have h := congrFun hslope i
    simpa only [regressionSlope, Pi.zero_apply] using h
  apply Matrix.ext
  intro i j
  refine Fin.lastCases ?_ (fun i ↦ ?_) i
  · refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · simpa using hR.2 (Fin.last n)
    · rw [Matrix.one_apply, if_neg (Fin.castSucc_ne_last j).symm]
      exact (hsymm.apply (Fin.castSucc j) (Fin.last n)).trans (hcol j)
  · refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · simpa using hcol i
    · have h := congrFun (congrFun hsub i) j
      change R (Fin.castSucc i) (Fin.castSucc j) =
        (1 : Matrix (Fin n) (Fin n) ℝ) i j at h
      simpa only [Matrix.one_apply, Fin.castSucc_inj] using h

private theorem symmetricRectangle_step_strict
    {n : ℕ} {R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hR : IsCorrelation R) (hslope : regressionSlope R ≠ 0)
    (rad : Fin (n + 1) → ℝ) (hrad : ∀ i, 0 < rad i)
    (hpi : Measure.pi (fun _ : Fin (n + 1) ↦ gaussianReal 0 1) =
      (volume : Measure (Fin (n + 1) → ℝ)).withDensity piGaussianDensity) :
    gaussianReal 0 1 (Icc (-rad (Fin.last n)) (rad (Fin.last n))) *
        multivariateGaussian (0 : Coord n) (R.submatrix Fin.castSucc Fin.castSucc)
          (symmetricRectangle (fun i ↦ rad (Fin.castSucc i))) <
      multivariateGaussian (0 : Coord (n + 1)) R (symmetricRectangle rad) := by
  let rad' : Fin n → ℝ := fun i ↦ rad (Fin.castSucc i)
  let q := regressionShiftMass R rad'
  have hq := measurable_isLogConcave_regressionShiftMass R rad' hpi
  have heven := regressionShiftMass_even R rad' hpi
  have hanti := hq.2.antitoneOn_nonneg_of_even heven
  have hfinite : (∫⁻ t, q t ∂gaussianReal 0 1) ≠ ∞ := by
    rw [lintegral_regressionShiftMass_eq_marginal_symmetricRectangle hR.1 hR.2]
    exact measure_ne_top _ _
  have hpositive : 0 < ∫⁻ t, q t ∂gaussianReal 0 1 := by
    let R' := R.submatrix Fin.castSucc Fin.castSucc
    have hR' : IsCorrelation R' :=
      ⟨hR.1.submatrix Fin.castSucc, fun i ↦ hR.2 (Fin.castSucc i)⟩
    have hprod :
        0 < ∏ i : Fin n, gaussianReal 0 1 (Icc (-rad' i) (rad' i)) := by
      rw [pos_iff_ne_zero, Finset.prod_ne_zero_iff]
      exact fun i _ ↦ (gaussianReal_Icc_pos_SymmetricRectangle (hrad (Fin.castSucc i))).ne'
    rw [lintegral_regressionShiftMass_eq_marginal_symmetricRectangle hR.1 hR.2]
    exact hprod.trans_le
      (symmetricRectangle_ge_iid R' hR' rad' fun i ↦ (hrad (Fin.castSucc i)).le)
  have htend := regressionShiftMass_tendsto_atTop_of_slope_ne_zero R rad' hpi hslope
  have hineq := measure_Icc_mul_lintegral_lt_setLIntegral_of_antitone
    hq.1 hanti heven (hrad (Fin.last n)) hfinite hpositive htend
  change gaussianReal 0 1 (Icc (-rad (Fin.last n)) (rad (Fin.last n))) *
      (∫⁻ t, q t ∂gaussianReal 0 1) <
        ∫⁻ t in Icc (-rad (Fin.last n)) (rad (Fin.last n)),
          q t ∂gaussianReal 0 1 at hineq
  rw [lintegral_regressionShiftMass_eq_marginal_symmetricRectangle hR.1 hR.2] at hineq
  rw [← multivariateGaussian_symmetricRectangle_eq_setLIntegral_regressionShiftMass
    hR.1 hR.2 rad] at hineq
  simpa only [q, rad'] using hineq

/-- A finite nondegenerate symmetric rectangle is strict unless `R = I`. -/
theorem symmetricRectangle_gt_iid_of_ne_one
    {m : ℕ}
    (R : Matrix (Fin m) (Fin m) ℝ)
    (hR : IsCorrelation R)
    (hRne : R ≠ (1 : Matrix (Fin m) (Fin m) ℝ))
    (rad : Fin m → ℝ)
    (hrad : ∀ i, 0 < rad i) :
    (∏ i, gaussianReal 0 1 (Set.Icc (-rad i) (rad i))) <
      multivariateGaussian (0 : Coord m) R (symmetricRectangle rad) := by
  induction m with
  | zero =>
      exact (hRne (Subsingleton.elim R 1)).elim
  | succ n ih =>
      let R' := R.submatrix Fin.castSucc Fin.castSucc
      let rad' : Fin n → ℝ := fun i ↦ rad (Fin.castSucc i)
      have hR' : IsCorrelation R' :=
        ⟨hR.1.submatrix Fin.castSucc, fun i ↦ hR.2 (Fin.castSucc i)⟩
      have hrad' : ∀ i, 0 < rad' i := fun i ↦ hrad (Fin.castSucc i)
      have hlastpos :
          0 < gaussianReal 0 1 (Icc (-rad (Fin.last n)) (rad (Fin.last n))) :=
        gaussianReal_Icc_pos_SymmetricRectangle (hrad (Fin.last n))
      have hpi : Measure.pi (fun _ : Fin (n + 1) ↦ gaussianReal 0 1) =
          (volume : Measure (Fin (n + 1) → ℝ)).withDensity piGaussianDensity := by
        change Measure.pi (fun _ : Fin (n + 1) ↦ gaussianReal 0 1) =
          (volume : Measure (Fin (n + 1) → ℝ)).withDensity
            (fun x ↦ ∏ i, gaussianPDF 0 1 (x i))
        exact WeakSimplex.Vendor.StatLean.AsymptoticStatistics.pi_gaussianReal_eq_withDensity
      rw [Fin.prod_univ_castSucc]
      by_cases hslope : regressionSlope R = 0
      · have hR'ne : R' ≠ (1 : Matrix (Fin n) (Fin n) ℝ) := fun h ↦
          hRne (eq_one_of_submatrix_eq_one_of_regressionSlope_eq_zero hR h hslope)
        have hind := ih R' hR' hR'ne rad' hrad'
        have hmul :
            gaussianReal 0 1 (Icc (-rad (Fin.last n)) (rad (Fin.last n))) *
                (∏ i : Fin n, gaussianReal 0 1 (Icc (-rad' i) (rad' i))) <
              gaussianReal 0 1 (Icc (-rad (Fin.last n)) (rad (Fin.last n))) *
                multivariateGaussian (0 : Coord n) R' (symmetricRectangle rad') :=
          ENNReal.mul_lt_mul_right hlastpos.ne'
            (measure_ne_top (gaussianReal 0 1) _) hind
        have hstep := symmetricRectangle_step hR.1 hR.2 rad
          (hrad (Fin.last n)).le hpi
        calc
          (∏ i : Fin n, gaussianReal 0 1
                (Icc (-rad (Fin.castSucc i)) (rad (Fin.castSucc i)))) *
              gaussianReal 0 1 (Icc (-rad (Fin.last n)) (rad (Fin.last n))) =
              gaussianReal 0 1 (Icc (-rad (Fin.last n)) (rad (Fin.last n))) *
                (∏ i : Fin n, gaussianReal 0 1 (Icc (-rad' i) (rad' i))) := by
            simp only [rad']
            ac_rfl
          _ < gaussianReal 0 1 (Icc (-rad (Fin.last n)) (rad (Fin.last n))) *
              multivariateGaussian (0 : Coord n) R' (symmetricRectangle rad') := hmul
          _ ≤ multivariateGaussian (0 : Coord (n + 1)) R
              (symmetricRectangle rad) := by
            simpa only [R', rad'] using hstep
      · have hind := symmetricRectangle_ge_iid R' hR' rad' fun i ↦ (hrad' i).le
        have hmul :
            gaussianReal 0 1 (Icc (-rad (Fin.last n)) (rad (Fin.last n))) *
                (∏ i : Fin n, gaussianReal 0 1 (Icc (-rad' i) (rad' i))) ≤
              gaussianReal 0 1 (Icc (-rad (Fin.last n)) (rad (Fin.last n))) *
                multivariateGaussian (0 : Coord n) R' (symmetricRectangle rad') :=
          mul_le_mul_right hind _
        have hstep := symmetricRectangle_step_strict hR hslope rad hrad hpi
        calc
          (∏ i : Fin n, gaussianReal 0 1
                (Icc (-rad (Fin.castSucc i)) (rad (Fin.castSucc i)))) *
              gaussianReal 0 1 (Icc (-rad (Fin.last n)) (rad (Fin.last n))) =
              gaussianReal 0 1 (Icc (-rad (Fin.last n)) (rad (Fin.last n))) *
                (∏ i : Fin n, gaussianReal 0 1 (Icc (-rad' i) (rad' i))) := by
            simp only [rad']
            ac_rfl
          _ ≤ gaussianReal 0 1 (Icc (-rad (Fin.last n)) (rad (Fin.last n))) *
              multivariateGaussian (0 : Coord n) R' (symmetricRectangle rad') := hmul
          _ < multivariateGaussian (0 : Coord (n + 1)) R
              (symmetricRectangle rad) := by
            simpa only [R', rad'] using hstep

private theorem multivariateGaussian_one_symmetricRectangle
    {m : ℕ} (rad : Fin m → ℝ) :
    multivariateGaussian (0 : Coord m) (1 : Matrix (Fin m) (Fin m) ℝ)
        (symmetricRectangle rad) =
      ∏ i, gaussianReal 0 1 (Icc (-rad i) (rad i)) := by
  rw [multivariateGaussian_zero_one, ← map_pi_eq_stdGaussian]
  rw [Measure.map_apply (by fun_prop) (measurableSet_symmetricRectangle rad)]
  rw [show (WithLp.toLp 2) ⁻¹' symmetricRectangle rad =
      Set.pi Set.univ (fun i : Fin m ↦ Icc (-rad i) (rad i)) by
    ext x
    simp only [Set.mem_preimage, symmetricRectangle, Set.mem_setOf_eq, Set.mem_pi,
      Set.mem_univ, true_implies]]
  rw [Measure.pi_pi]

/-- Equality for finite positive radii characterizes the identity covariance. -/
theorem symmetricRectangle_eq_iid_iff
    {m : ℕ}
    (R : Matrix (Fin m) (Fin m) ℝ)
    (hR : IsCorrelation R)
    (rad : Fin m → ℝ)
    (hrad : ∀ i, 0 < rad i) :
    multivariateGaussian (0 : Coord m) R (symmetricRectangle rad) =
        ∏ i, gaussianReal 0 1 (Set.Icc (-rad i) (rad i)) ↔
      R = (1 : Matrix (Fin m) (Fin m) ℝ) := by
  constructor
  · intro hEq
    by_contra hRne
    exact (not_lt_of_ge hEq.le)
      (symmetricRectangle_gt_iid_of_ne_one R hR hRne rad hrad)
  · intro hEq
    subst R
    exact multivariateGaussian_one_symmetricRectangle rad


end WeakSimplex

end
end


-- ===== module Solutions.WSC.Product.EvenLayerCake =====
section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MatrixOrder Topology

namespace WeakSimplex

private theorem symmetricConvex_ae_centeredInterval_or_univ
    (S : Set ℝ) (hS_conv : Convex ℝ S)
    (hS_symm : ∀ x, -x ∈ S ↔ x ∈ S) :
    S = Set.univ ∨
      ∃ r : ℝ, 0 ≤ r ∧ S =ᵐ[gaussianReal 0 1] Set.Icc (-r) r := by
  haveI : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rcases S.eq_empty_or_nonempty with hS_empty | hS_nonempty
  · right
    refine ⟨0, le_rfl, ?_⟩
    rw [hS_empty]
    simpa using
      (Ioo_ae_eq_Icc (a := (0 : ℝ)) (b := 0) (μ := gaussianReal 0 1))
  · by_cases hS_bdd : BddAbove S
    · right
      have hS_neg : -S = S := by
        ext x
        simpa using hS_symm x
      have hS_bddBelow : BddBelow S := by
        rw [← hS_neg]
        exact bddBelow_neg.mpr hS_bdd
      have hinf : sInf S = -sSup S := by
        calc
          sInf S = sInf (-S) := by rw [hS_neg]
          _ = -sSup S := Real.sInf_neg S
      have hzero : 0 ∈ S := by
        obtain ⟨x, hx⟩ := hS_nonempty
        have hnx : -x ∈ S := (hS_symm x).2 hx
        have hmid := hS_conv hx hnx (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
        convert hmid using 1
        all_goals ring
      have hr : 0 ≤ sSup S := le_csSup hS_bdd hzero
      refine ⟨sSup S, hr, ?_⟩
      have hinner : Set.Ioo (-sSup S) (sSup S) ⊆ S := by
        rw [← hinf]
        exact (hS_conv.isConnected hS_nonempty).Ioo_csInf_csSup_subset hS_bddBelow hS_bdd
      have houter : S ⊆ Set.Icc (-sSup S) (sSup S) := by
        rw [← hinf]
        exact subset_Icc_csInf_csSup hS_bddBelow hS_bdd
      filter_upwards [Ioo_ae_eq_Icc
        (a := -sSup S) (b := sSup S) (μ := gaussianReal 0 1)] with x hx
      apply propext
      constructor
      · intro hxS
        exact houter hxS
      · intro hxclosed
        apply hinner
        change Set.Ioo (-sSup S) (sSup S) x
        rw [hx]
        exact hxclosed
    · left
      apply Set.eq_univ_of_forall
      intro x
      obtain ⟨y, hyS, hy⟩ := not_bddAbove_iff.mp hS_bdd |x|
      have hnyS : -y ∈ S := (hS_symm y).2 hyS
      have hxIcc : x ∈ Set.Icc (-y) y := by
        rw [Set.mem_Icc]
        exact ⟨(by linarith [neg_abs_le x]), (le_abs_self x).trans hy.le⟩
      exact hS_conv.ordConnected.out hnyS hyS hxIcc

private noncomputable def centeredIntervalApproxRadius
    (S : Set ℝ) (hS_conv : Convex ℝ S)
    (hS_symm : ∀ x, -x ∈ S ↔ x ∈ S) (n : ℕ) : ℝ :=
  if h : S = Set.univ then n
  else Classical.choose
    ((symmetricConvex_ae_centeredInterval_or_univ S hS_conv hS_symm).resolve_left h)

private theorem centeredIntervalApproxRadius_nonneg
    (S : Set ℝ) (hS_conv : Convex ℝ S)
    (hS_symm : ∀ x, -x ∈ S ↔ x ∈ S) (n : ℕ) :
    0 ≤ centeredIntervalApproxRadius S hS_conv hS_symm n := by
  classical
  by_cases h : S = Set.univ
  · simp [centeredIntervalApproxRadius, h]
  · rw [centeredIntervalApproxRadius, dif_neg h]
    exact Classical.choose_spec
      ((symmetricConvex_ae_centeredInterval_or_univ S hS_conv hS_symm).resolve_left h) |>.1

private theorem centeredIntervalApproxRadius_ae
    (S : Set ℝ) (hS_conv : Convex ℝ S)
    (hS_symm : ∀ x, -x ∈ S ↔ x ∈ S) (n : ℕ)
    (hS_ne : S ≠ Set.univ) :
    S =ᵐ[gaussianReal 0 1]
      Set.Icc (-centeredIntervalApproxRadius S hS_conv hS_symm n)
        (centeredIntervalApproxRadius S hS_conv hS_symm n) := by
  rw [centeredIntervalApproxRadius, dif_neg hS_ne]
  exact Classical.choose_spec
    ((symmetricConvex_ae_centeredInterval_or_univ S hS_conv hS_symm).resolve_left hS_ne) |>.2

private theorem centeredIntervalApproxRadius_eq_natCast
    (S : Set ℝ) (hS_conv : Convex ℝ S)
    (hS_symm : ∀ x, -x ∈ S ↔ x ∈ S) (n : ℕ)
    (hS : S = Set.univ) :
    centeredIntervalApproxRadius S hS_conv hS_symm n = n := by
  simp [centeredIntervalApproxRadius, hS]

private theorem iUnion_centered_nat_Icc :
    (⋃ n : ℕ, Set.Icc (-(n : ℝ)) n) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨n, hn⟩ := exists_nat_ge |x|
  rw [Set.mem_iUnion]
  refine ⟨n, ?_⟩
  exact ⟨(neg_le_of_abs_le hn), (le_abs_self x).trans hn⟩

private theorem symmetricConvexSet_product_ge_iid_of_posDef
    {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) (hR : R.PosDef)
    (hdiag : ∀ i, R i i = 1) (S : Fin m → Set ℝ)
    (hS_conv : ∀ i, Convex ℝ (S i))
    (hS_symm : ∀ i x, -x ∈ S i ↔ x ∈ S i) :
    (∏ i, gaussianReal 0 1 (S i)) ≤
      multivariateGaussian (0 : Coord m) R {x | ∀ i, x i ∈ S i} := by
  classical
  let rad : Fin m → ℕ → ℝ := fun i n ↦
    centeredIntervalApproxRadius (S i) (hS_conv i) (hS_symm i) n
  have hrad_nonneg (i : Fin m) (n : ℕ) : 0 ≤ rad i n :=
    centeredIntervalApproxRadius_nonneg (S i) (hS_conv i) (hS_symm i) n
  have hrect_le (n : ℕ) :
      multivariateGaussian (0 : Coord m) R (symmetricRectangle (fun i ↦ rad i n)) ≤
        multivariateGaussian (0 : Coord m) R {x | ∀ i, x i ∈ S i} := by
    apply measure_mono_ae
    have hi (i : Fin m) : ∀ᵐ x ∂multivariateGaussian (0 : Coord m) R,
        x i ∈ Set.Icc (-rad i n) (rad i n) → x i ∈ S i := by
      by_cases hSi : S i = Set.univ
      · filter_upwards with x
        simp [hSi]
      · have hmp : MeasurePreserving (fun x : Coord m ↦ x i)
            (multivariateGaussian (0 : Coord m) R) (gaussianReal 0 1) := by
          simpa [hdiag i] using
            (measurePreserving_eval_multivariateGaussian
              (μ := (0 : Coord m)) hR.posSemidef (i := i))
        have hae := centeredIntervalApproxRadius_ae
          (S i) (hS_conv i) (hS_symm i) n hSi
        have hpre := hmp.quasiMeasurePreserving.preimage_ae_eq hae.symm
        filter_upwards [hpre] with x hx hxi
        exact hx.mp hxi
    have hall : ∀ᵐ x ∂multivariateGaussian (0 : Coord m) R,
        ∀ i, x i ∈ Set.Icc (-rad i n) (rad i n) → x i ∈ S i :=
      Filter.eventually_all.mpr hi
    filter_upwards [hall] with x hx hrect i
    exact hx i (hrect i)
  have hineq (n : ℕ) :
      (∏ i, gaussianReal 0 1 (Set.Icc (-rad i n) (rad i n))) ≤
        multivariateGaussian (0 : Coord m) R {x | ∀ i, x i ∈ S i} :=
    (symmetricRectangle_ge_iid_of_posDef R hR hdiag (fun i ↦ rad i n)
      (fun i ↦ hrad_nonneg i n)).trans (hrect_le n)
  have hfactor_tendsto (i : Fin m) :
      Tendsto (fun n : ℕ ↦ gaussianReal 0 1 (Set.Icc (-rad i n) (rad i n)))
        Filter.atTop (nhds (gaussianReal 0 1 (S i))) := by
    by_cases hSi : S i = Set.univ
    · have hmono : Monotone (fun n : ℕ ↦ Set.Icc (-(n : ℝ)) n) := by
        intro n k hnk
        exact Set.Icc_subset_Icc
          (neg_le_neg (by exact_mod_cast hnk : (n : ℝ) ≤ k))
          (by exact_mod_cast hnk)
      have ht := tendsto_measure_iUnion_atTop
        (μ := gaussianReal 0 1) hmono
      rw [show (⋃ n : ℕ, Set.Icc (-(n : ℝ)) n) = Set.univ from
        iUnion_centered_nat_Icc] at ht
      simp only [measure_univ] at ht
      change Tendsto (fun n : ℕ ↦ gaussianReal 0 1 (Set.Icc (-(n : ℝ)) n))
        atTop (nhds 1) at ht
      simpa [rad, centeredIntervalApproxRadius_eq_natCast
        (S i) (hS_conv i) (hS_symm i), hSi] using ht
    · have hae := centeredIntervalApproxRadius_ae
        (S i) (hS_conv i) (hS_symm i) 0 hSi
      have hmeasure : gaussianReal 0 1
          (Set.Icc (-rad i 0) (rad i 0)) = gaussianReal 0 1 (S i) := by
        exact measure_congr hae.symm
      have hrad_const (n : ℕ) : rad i n = rad i 0 := by
        simp only [rad, centeredIntervalApproxRadius, dif_neg hSi]
      have heq :
          (fun n : ℕ ↦ gaussianReal 0 1 (Set.Icc (-rad i n) (rad i n))) =
            fun _ ↦ gaussianReal 0 1 (S i) := by
        funext n
        rw [hrad_const, hmeasure]
      rw [heq]
      exact tendsto_const_nhds
  have hprod_tendsto :
      Tendsto
        (fun n : ℕ ↦ ∏ i, gaussianReal 0 1 (Set.Icc (-rad i n) (rad i n)))
        Filter.atTop (nhds (∏ i, gaussianReal 0 1 (S i))) := by
    simpa using
      ENNReal.tendsto_finsetProd_of_ne_top Finset.univ
        (fun i _ ↦ hfactor_tendsto i)
        (fun i _ ↦ (measure_ne_top (gaussianReal 0 1) (S i)))
  exact le_of_tendsto hprod_tendsto (Filter.Eventually.of_forall hineq)

private theorem lintegral_Iio_one_restrict_Ioi (a : ℝ) :
    (∫⁻ t, (Set.Iio a).indicator (fun _ ↦ (1 : ℝ≥0∞)) t
      ∂(volume.restrict (Set.Ioi 0))) = ENNReal.ofReal a := by
  rw [lintegral_indicator measurableSet_Iio, setLIntegral_one,
    Measure.restrict_apply measurableSet_Iio]
  have hinter : Set.Iio a ∩ Set.Ioi 0 = Set.Ioo 0 a := by
    ext x
    simp [and_comm]
  rw [hinter, Real.volume_Ioo]
  simp

private def positiveLevelMeasure {m : ℕ} : Measure (Fin m → ℝ) :=
  Measure.pi (fun _ ↦ volume.restrict (Set.Ioi 0))

private instance positiveLevelMeasure_sigmaFinite {m : ℕ} :
    SigmaFinite (positiveLevelMeasure (m := m)) := by
  dsimp [positiveLevelMeasure]
  infer_instance

private def productLevelIndicator {m : ℕ}
    (g : Fin m → ℝ → ℝ) (x : Coord m) (t : Fin m → ℝ) : ℝ≥0∞ :=
  ∏ i, if t i < g i (x i) then 1 else 0

private theorem measurable_uncurry_productLevelIndicator
    {m : ℕ} {g : Fin m → ℝ → ℝ}
    (hg_meas : ∀ i, Measurable (g i)) :
    Measurable (Function.uncurry (productLevelIndicator g)) := by
  change Measurable (fun p : Coord m × (Fin m → ℝ) ↦
    ∏ i, if p.2 i < g i (p.1 i) then (1 : ℝ≥0∞) else 0)
  apply Finset.measurable_prod Finset.univ
  intro i hi
  apply Measurable.ite
  · exact measurableSet_lt
      ((measurable_pi_apply i).comp measurable_snd)
      ((hg_meas i).comp
        ((EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp measurable_fst))
  · exact measurable_const
  · exact measurable_const

private theorem lintegral_productLevelIndicator_right
    {m : ℕ} (g : Fin m → ℝ → ℝ) (x : Coord m) :
    (∫⁻ t, productLevelIndicator g x t ∂positiveLevelMeasure) =
      ∏ i, ENNReal.ofReal (g i (x i)) := by
  change (∫⁻ t, ∏ i, if t i < g i (x i) then (1 : ℝ≥0∞) else 0
      ∂Measure.pi (fun _ : Fin m ↦ volume.restrict (Set.Ioi 0))) = _
  have hprod :=
    WeakSimplex.Vendor.StatLean.MeasureTheory.lintegral_fintype_prod_eq_prod
      (μ := fun _ : Fin m ↦ volume.restrict (Set.Ioi 0))
      (f := fun i t ↦ if t < g i (x i) then (1 : ℝ≥0∞) else 0)
      (fun i ↦ Measurable.ite (measurableSet_lt measurable_id measurable_const)
        measurable_const measurable_const)
  rw [hprod]
  · apply Finset.prod_congr rfl
    intro i hi
    have hfun : (fun t : ℝ ↦ if t < g i (x i) then (1 : ℝ≥0∞) else 0) =
        (Set.Iio (g i (x i))).indicator (fun _ ↦ 1) := by
      funext t
      by_cases ht : t < g i (x i) <;> simp [ht]
    rw [hfun, lintegral_Iio_one_restrict_Ioi]

private theorem lintegral_prod_ofReal_eq_lintegral_levelMeasure
    {m : ℕ} (g : Fin m → ℝ → ℝ)
    (hg_meas : ∀ i, Measurable (g i))
    (μ : Measure (Coord m)) [SFinite μ] :
    (∫⁻ x, ∏ i, ENNReal.ofReal (g i (x i)) ∂μ) =
      ∫⁻ t, μ {x | ∀ i, t i < g i (x i)} ∂positiveLevelMeasure := by
  have hjoint := measurable_uncurry_productLevelIndicator hg_meas
  calc
    (∫⁻ x, ∏ i, ENNReal.ofReal (g i (x i)) ∂μ) =
        ∫⁻ x, ∫⁻ t, productLevelIndicator g x t ∂positiveLevelMeasure ∂μ := by
      apply lintegral_congr
      intro x
      exact (lintegral_productLevelIndicator_right g x).symm
    _ = ∫⁻ t, ∫⁻ x, productLevelIndicator g x t ∂μ ∂positiveLevelMeasure := by
      exact lintegral_lintegral_swap hjoint.aemeasurable
    _ = ∫⁻ t, μ {x | ∀ i, t i < g i (x i)} ∂positiveLevelMeasure := by
      apply lintegral_congr
      intro t
      have hset : MeasurableSet {x : Coord m | ∀ i, t i < g i (x i)} := by
        rw [Set.setOf_forall]
        exact MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const
          ((hg_meas i).comp (EuclideanSpace.proj (𝕜 := ℝ) i).measurable)
      have hfun : (fun x : Coord m ↦ productLevelIndicator g x t) =
          {x | ∀ i, t i < g i (x i)}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        funext x
        by_cases hx : ∀ i, t i < g i (x i)
        · simp [productLevelIndicator, hx]
        · push Not at hx
          obtain ⟨i, hi⟩ := hx
          have hxnot : x ∉ {x : Coord m | ∀ i, t i < g i (x i)} := by
            intro hall
            exact (not_lt.mpr hi) (hall i)
          have hzero : (if t i < g i (x i) then (1 : ℝ≥0∞) else 0) = 0 := by
            simp [not_lt.mpr hi]
          rw [Set.indicator_of_notMem hxnot]
          exact Finset.prod_eq_zero (Finset.mem_univ i) hzero
      rw [hfun, lintegral_indicator hset, setLIntegral_one]

private theorem convex_strictSuperlevel_of_isLogConcave
    {g : ℝ → ℝ} (hg : IsLogConcave (fun x ↦ ENNReal.ofReal (g x)))
    {t : ℝ} (ht : 0 < t) :
    Convex ℝ {x | t < g x} := by
  intro x hx y hy a b ha hb hab
  by_cases ha_zero : a = 0
  · have hb_one : b = 1 := by linarith
    simpa [ha_zero, hb_one] using hy
  by_cases hb_zero : b = 0
  · have ha_one : a = 1 := by linarith
    simpa [hb_zero, ha_one] using hx
  have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha_zero)
  have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb_zero)
  have ha_lt : a < 1 := by linarith
  have hb_eq : b = 1 - a := by linarith
  have htx : ENNReal.ofReal t < ENNReal.ofReal (g x) :=
    ENNReal.ofReal_lt_ofReal_iff'.2 ⟨hx, ht.trans hx⟩
  have hty : ENNReal.ofReal t < ENNReal.ofReal (g y) :=
    ENNReal.ofReal_lt_ofReal_iff'.2 ⟨hy, ht.trans hy⟩
  have ht_ofReal_pos : 0 < ENNReal.ofReal t := ENNReal.ofReal_pos.2 ht
  have ht_ofReal_ne_top : ENNReal.ofReal t ≠ ∞ := ENNReal.ofReal_ne_top
  have ht_split : ENNReal.ofReal t =
      ENNReal.ofReal t ^ a * ENNReal.ofReal t ^ (1 - a) := by
    rw [← ENNReal.rpow_add a (1 - a) ht_ofReal_pos.ne' ht_ofReal_ne_top]
    norm_num
  have hpow_x : ENNReal.ofReal t ^ a < ENNReal.ofReal (g x) ^ a :=
    ENNReal.rpow_lt_rpow htx ha_pos
  have hpow_y : ENNReal.ofReal t ^ (1 - a) < ENNReal.ofReal (g y) ^ (1 - a) :=
    ENNReal.rpow_lt_rpow hty (by linarith)
  have hproduct : ENNReal.ofReal t ^ a * ENNReal.ofReal t ^ (1 - a) <
      ENNReal.ofReal (g x) ^ a * ENNReal.ofReal (g y) ^ (1 - a) :=
    ENNReal.mul_lt_mul hpow_x hpow_y
  have hlc := hg ha_pos ha_lt x y
  have hlevel : ENNReal.ofReal t <
      ENNReal.ofReal (g (a • x + (1 - a) • y)) := by
    calc
      ENNReal.ofReal t =
          ENNReal.ofReal t ^ a * ENNReal.ofReal t ^ (1 - a) := ht_split
      _ < ENNReal.ofReal (g x) ^ a * ENNReal.ofReal (g y) ^ (1 - a) := hproduct
      _ ≤ ENNReal.ofReal (g (a • x + (1 - a) • y)) := hlc
  rw [hb_eq]
  exact (ENNReal.ofReal_lt_ofReal_iff'.1 hlevel).1

private theorem lintegral_even_logConcave_product_of_posDef
    {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) (hR : R.PosDef)
    (hdiag : ∀ i, R i i = 1) (g : Fin m → ℝ → ℝ)
    (hg_meas : ∀ i, Measurable (g i))
    (hg_nonneg : ∀ i x, 0 ≤ g i x)
    (hg_even : ∀ i, Function.Even (g i))
    (hg_logConcave : ∀ i, IsLogConcave (fun x ↦ ENNReal.ofReal (g i x))) :
    (∏ i, ∫⁻ z, ENNReal.ofReal (g i z) ∂gaussianReal 0 1) ≤
      ∫⁻ x, ∏ i, ENNReal.ofReal (g i (x i))
        ∂multivariateGaussian (0 : Coord m) R := by
  have hscalar_layer (i : Fin m) :
      (∫⁻ z, ENNReal.ofReal (g i z) ∂gaussianReal 0 1) =
        ∫⁻ t, gaussianReal 0 1 {z | t < g i z}
          ∂(volume.restrict (Set.Ioi 0)) :=
    lintegral_eq_lintegral_meas_lt (gaussianReal 0 1)
      (Filter.Eventually.of_forall (hg_nonneg i)) (hg_meas i).aemeasurable
  have hlevel_meas (i : Fin m) :
      Measurable (fun t : ℝ ↦ gaussianReal 0 1 {z | t < g i z}) :=
    (show Antitone (fun t : ℝ ↦ gaussianReal 0 1 {z | t < g i z}) from by
      intro s t hst
      apply measure_mono
      intro z hz
      exact lt_of_le_of_lt hst hz).measurable
  have hproduct_layer :
      (∏ i, ∫⁻ z, ENNReal.ofReal (g i z) ∂gaussianReal 0 1) =
        ∫⁻ t, ∏ i, gaussianReal 0 1 {z | t i < g i z} ∂positiveLevelMeasure := by
    rw [show (∏ i, ∫⁻ z, ENNReal.ofReal (g i z) ∂gaussianReal 0 1) =
        ∏ i, ∫⁻ t, gaussianReal 0 1 {z | t < g i z}
          ∂(volume.restrict (Set.Ioi 0)) by
      exact Finset.prod_congr rfl fun i _ ↦ hscalar_layer i]
    symm
    exact WeakSimplex.Vendor.StatLean.MeasureTheory.lintegral_fintype_prod_eq_prod
      (fun i ↦ hlevel_meas i)
  have hpositive (i : Fin m) :
      ∀ᵐ t ∂positiveLevelMeasure, 0 < t i := by
    exact Measure.tendsto_eval_ae_ae.eventually (ae_restrict_mem measurableSet_Ioi)
  have hpositive_all :
      ∀ᵐ t ∂positiveLevelMeasure, ∀ i, 0 < t i :=
    Filter.eventually_all.mpr hpositive
  have hlevel_ineq : ∀ᵐ t ∂positiveLevelMeasure,
      (∏ i, gaussianReal 0 1 {z | t i < g i z}) ≤
        multivariateGaussian (0 : Coord m) R {x | ∀ i, t i < g i (x i)} := by
    filter_upwards [hpositive_all] with t ht
    apply symmetricConvexSet_product_ge_iid_of_posDef R hR hdiag
    · intro i
      exact convex_strictSuperlevel_of_isLogConcave (hg_logConcave i) (ht i)
    · intro i x
      simp only [Set.mem_setOf_eq]
      rw [hg_even i x]
  rw [hproduct_layer,
    lintegral_prod_ofReal_eq_lintegral_levelMeasure g hg_meas
      (multivariateGaussian (0 : Coord m) R)]
  exact lintegral_mono_ae hlevel_ineq

private theorem exists_norm_bound_of_isBounded_range_EvenLayerCake
    {X : Type*} {f : X → ℝ} (hf : Bornology.IsBounded (Set.range f)) :
    ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).1 hf
  refine ⟨C, fun x ↦ ?_⟩
  simpa [Metric.mem_closedBall, dist_eq_norm] using hC (Set.mem_range_self x)

/-- Even one-dimensional factors lift the centered Gaussian rectangle comparison to products. -/
theorem even_logConcave_product_of_posDef
    {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) (hR : R.PosDef)
    (hdiag : ∀ i, R i i = 1) (g : Fin m → ℝ → ℝ)
    (hg_meas : ∀ i, Measurable (g i))
    (hg_nonneg : ∀ i x, 0 ≤ g i x)
    (hg_bounded : ∀ i, Bornology.IsBounded (Set.range (g i)))
    (hg_even : ∀ i, Function.Even (g i))
    (hg_logConcave : ∀ i, IsLogConcave (fun x ↦ ENNReal.ofReal (g i x))) :
    (∏ i, ∫ z, g i z ∂gaussianReal 0 1) ≤
      ∫ x, ∏ i, g i (x i) ∂multivariateGaussian (0 : Coord m) R := by
  classical
  have hfactor_int (i : Fin m) : Integrable (g i) (gaussianReal 0 1) := by
    obtain ⟨C, hC⟩ := exists_norm_bound_of_isBounded_range_EvenLayerCake (hg_bounded i)
    have hint := (integrable_const (1 : ℝ) :
      Integrable (fun _ : ℝ ↦ (1 : ℝ)) (gaussianReal 0 1))
    have hmul := hint.bdd_mul (hg_meas i).aestronglyMeasurable
      (Filter.Eventually.of_forall hC)
    simpa using hmul
  have hfactor_integral_nonneg (i : Fin m) :
      0 ≤ ∫ z, g i z ∂gaussianReal 0 1 :=
    integral_nonneg (hg_nonneg i)
  choose C hC using fun i ↦ exists_norm_bound_of_isBounded_range_EvenLayerCake (hg_bounded i)
  have hcoord_meas (i : Fin m) : Measurable (fun x : Coord m ↦ g i (x i)) :=
    (hg_meas i).comp (EuclideanSpace.proj (𝕜 := ℝ) i).measurable
  have hcoord_bound (i : Fin m) :
      ∀ x : Coord m, ‖g i (x i)‖ ≤ C i := fun x ↦ hC i (x i)
  have hproduct_int_finset (s : Finset (Fin m)) :
      Integrable (fun x : Coord m ↦ ∏ i ∈ s, g i (x i))
        (multivariateGaussian (0 : Coord m) R) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi hs =>
        have hmul := hs.bdd_mul (hcoord_meas i).aestronglyMeasurable
          (Filter.Eventually.of_forall (hcoord_bound i))
        simpa [Finset.prod_insert hi] using hmul
  have hproduct_int :
      Integrable (fun x : Coord m ↦ ∏ i, g i (x i))
        (multivariateGaussian (0 : Coord m) R) := by
    simpa using hproduct_int_finset Finset.univ
  have hproduct_nonneg :
      ∀ x : Coord m, 0 ≤ ∏ i, g i (x i) := fun x ↦
    Finset.prod_nonneg fun i _ ↦ hg_nonneg i (x i)
  have hleft_ofReal :
      ENNReal.ofReal (∏ i, ∫ z, g i z ∂gaussianReal 0 1) =
        ∏ i, ∫⁻ z, ENNReal.ofReal (g i z) ∂gaussianReal 0 1 := by
    rw [ENNReal.ofReal_prod_of_nonneg
      (fun i _ ↦ hfactor_integral_nonneg i)]
    apply Finset.prod_congr rfl
    intro i hi
    exact ofReal_integral_eq_lintegral_ofReal (hfactor_int i)
      (Filter.Eventually.of_forall (hg_nonneg i))
  have hright_ofReal :
      ENNReal.ofReal
          (∫ x, ∏ i, g i (x i) ∂multivariateGaussian (0 : Coord m) R) =
        ∫⁻ x, ∏ i, ENNReal.ofReal (g i (x i))
          ∂multivariateGaussian (0 : Coord m) R := by
    rw [ofReal_integral_eq_lintegral_ofReal hproduct_int
      (Filter.Eventually.of_forall hproduct_nonneg)]
    apply lintegral_congr
    intro x
    exact ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hg_nonneg i (x i)
  apply (ENNReal.ofReal_le_ofReal_iff
    (integral_nonneg hproduct_nonneg)).1
  rw [hleft_ofReal, hright_ofReal]
  exact lintegral_even_logConcave_product_of_posDef R hR hdiag g hg_meas hg_nonneg
    hg_even hg_logConcave



end WeakSimplex

end
end


-- ===== module Solutions.WSC.Product.SumDifference =====
section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace WeakSimplex

section GaussianRotation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

private def gaussianSumDifference (p : E × E) : E × E :=
  ((1 / Real.sqrt 2) • (p.1 + p.2), (1 / Real.sqrt 2) • (p.1 - p.2))

omit [CompleteSpace E] in
private theorem measurable_gaussianSumDifference :
    Measurable (gaussianSumDifference : E × E → E × E) := by
  unfold gaussianSumDifference
  fun_prop

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] in
private theorem gaussianSumDifference_eq_rotation_swap (p : E × E) :
    gaussianSumDifference p =
      ContinuousLinearMap.rotation (E := E) (Real.pi / 4) p.swap := by
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsqrt_sq : Real.sqrt 2 ^ 2 = 2 := by norm_num
  have hcoef : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
    field_simp [ne_of_gt hsqrt_pos]
    exact hsqrt_sq
  rw [gaussianSumDifference, ContinuousLinearMap.rotation_apply]
  simp only [Real.cos_pi_div_four, Real.sin_pi_div_four, hcoef]
  ext <;> simp [smul_add, sub_eq_add_neg, add_comm]

private theorem map_gaussianSumDifference_eq_prod {μ : Measure E} [IsGaussian μ]
    (hμ : μ[id] = 0) :
    Measure.map gaussianSumDifference (μ.prod μ) = μ.prod μ := by
  calc
    Measure.map gaussianSumDifference (μ.prod μ) =
        Measure.map (ContinuousLinearMap.rotation (E := E) (Real.pi / 4))
          (Measure.map Prod.swap (μ.prod μ)) := by
      symm
      calc
        Measure.map (ContinuousLinearMap.rotation (E := E) (Real.pi / 4))
            (Measure.map Prod.swap (μ.prod μ)) =
            Measure.map
              ((ContinuousLinearMap.rotation (E := E) (Real.pi / 4)) ∘ Prod.swap)
              (μ.prod μ) := Measure.map_map
                (ContinuousLinearMap.rotation (E := E) (Real.pi / 4)).measurable
                measurable_swap
        _ = Measure.map gaussianSumDifference (μ.prod μ) := by
          congr 1
          funext p
          exact (gaussianSumDifference_eq_rotation_swap p).symm
    _ = Measure.map (ContinuousLinearMap.rotation (E := E) (Real.pi / 4))
        (μ.prod μ) := by
      rw [Measure.prod_swap]
    _ = μ.prod μ := IsGaussian.map_rotation_eq_self hμ (Real.pi / 4)

end GaussianRotation

/-- The normalized sum and difference of two centered multivariate Gaussians have product law. -/
theorem map_multivariateGaussian_sumDifference_eq_prod
    {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) :
    Measure.map
        (fun p : Coord m × Coord m ↦
          ((1 / Real.sqrt 2) • (p.1 + p.2),
            (1 / Real.sqrt 2) • (p.1 - p.2)))
        ((multivariateGaussian (0 : Coord m) R).prod
          (multivariateGaussian (0 : Coord m) R)) =
      (multivariateGaussian (0 : Coord m) R).prod
        (multivariateGaussian (0 : Coord m) R) := by
  exact map_gaussianSumDifference_eq_prod (by simp)

private def coordProduct {m : ℕ} (h : Fin m → ℝ → ℝ) (x : Coord m) : ℝ :=
  ∏ i, h i (x i)

/-- The one-dimensional factor obtained after fixing the normalized average coordinate. -/
def fixedAverageFactor
    (h : ℝ → ℝ) (u v : ℝ) : ℝ :=
  h ((u + v) / Real.sqrt 2) * h ((u - v) / Real.sqrt 2)

private theorem measurable_fixedAverageFactor
    {h : ℝ → ℝ} (hh : Measurable h) (u : ℝ) :
    Measurable (fixedAverageFactor h u) := by
  exact (hh.comp ((measurable_const.add measurable_id).div_const _)).mul
    (hh.comp ((measurable_const.sub measurable_id).div_const _))

private theorem fixedAverageFactor_nonneg
    {h : ℝ → ℝ} (hh : ∀ x, 0 ≤ h x) (u v : ℝ) :
    0 ≤ fixedAverageFactor h u v :=
  mul_nonneg (hh _) (hh _)

private theorem fixedAverageFactor_even
    (h : ℝ → ℝ) (u : ℝ) : Function.Even (fixedAverageFactor h u) := by
  intro v
  have hplus : (u + -v) / Real.sqrt 2 = (u - v) / Real.sqrt 2 := by ring
  have hminus : (u - -v) / Real.sqrt 2 = (u + v) / Real.sqrt 2 := by ring
  simp only [fixedAverageFactor, hplus, hminus, mul_comm]

private theorem isLogConcave_comp_add_const_div_sqrtTwo
    {h : ℝ → ℝ≥0∞} (hh : IsLogConcave h) (u : ℝ) :
    IsLogConcave (fun v ↦ h ((u + v) / Real.sqrt 2)) := by
  intro t ht_pos ht_lt x y
  have hmain := hh ht_pos ht_lt ((u + x) / Real.sqrt 2) ((u + y) / Real.sqrt 2)
  have harg : t * ((u + x) / Real.sqrt 2) +
      (1 - t) * ((u + y) / Real.sqrt 2) =
        (u + (t * x + (1 - t) * y)) / Real.sqrt 2 := by ring
  simpa only [smul_eq_mul, harg] using hmain

private theorem isLogConcave_comp_sub_const_div_sqrtTwo
    {h : ℝ → ℝ≥0∞} (hh : IsLogConcave h) (u : ℝ) :
    IsLogConcave (fun v ↦ h ((u - v) / Real.sqrt 2)) := by
  intro t ht_pos ht_lt x y
  have hmain := hh ht_pos ht_lt ((u - x) / Real.sqrt 2) ((u - y) / Real.sqrt 2)
  have harg : t * ((u - x) / Real.sqrt 2) +
      (1 - t) * ((u - y) / Real.sqrt 2) =
        (u - (t * x + (1 - t) * y)) / Real.sqrt 2 := by ring
  simpa only [smul_eq_mul, harg] using hmain

private theorem isLogConcave_fixedAverageFactor
    {h : ℝ → ℝ} (hh_nonneg : ∀ x, 0 ≤ h x)
    (hh_lc : IsLogConcave (fun x ↦ ENNReal.ofReal (h x))) (u : ℝ) :
    IsLogConcave (fun v ↦ ENNReal.ofReal (fixedAverageFactor h u v)) := by
  have hplus := isLogConcave_comp_add_const_div_sqrtTwo hh_lc u
  have hminus := isLogConcave_comp_sub_const_div_sqrtTwo hh_lc u
  convert hplus.mul hminus using 1
  funext v
  exact ENNReal.ofReal_mul (hh_nonneg _)

private theorem exists_norm_bound_of_isBounded_range_SumDifference
    {X : Type*} {f : X → ℝ} (hf : Bornology.IsBounded (Set.range f)) :
    ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).1 hf
  refine ⟨C, fun x ↦ ?_⟩
  simpa [Metric.mem_closedBall, dist_eq_norm] using hC (Set.mem_range_self x)

private theorem isBounded_range_fixedAverageFactor
    {h : ℝ → ℝ} (hh : Bornology.IsBounded (Set.range h)) (u : ℝ) :
    Bornology.IsBounded (Set.range (fixedAverageFactor h u)) := by
  obtain ⟨C, hC⟩ := exists_norm_bound_of_isBounded_range_SumDifference hh
  apply (Metric.isBounded_closedBall :
    Bornology.IsBounded (Metric.closedBall (0 : ℝ) (C ^ 2))).subset
  rintro z ⟨v, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  simp only [fixedAverageFactor, norm_mul, pow_two]
  have hC_nonneg : 0 ≤ C := (norm_nonneg (h 0)).trans (hC 0)
  exact mul_le_mul (hC _) (hC _) (norm_nonneg _) hC_nonneg

private theorem integrable_of_measurable_isBounded_range
    {X : Type*} [MeasurableSpace X] [Nonempty X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ}
    (hf_meas : Measurable f) (hf_bounded : Bornology.IsBounded (Set.range f)) :
    Integrable f μ := by
  obtain ⟨C, hC⟩ := exists_norm_bound_of_isBounded_range_SumDifference hf_bounded
  let x₀ : X := Classical.choice inferInstance
  have hC_nonneg : 0 ≤ C := (norm_nonneg (f x₀)).trans (hC x₀)
  refine Integrable.mono' (integrable_const C) hf_meas.aestronglyMeasurable ?_
  filter_upwards with x
  simpa [abs_of_nonneg hC_nonneg] using hC x

/-- Integrating a fixed-average factor gives normalized self-convolution. -/
theorem integral_fixedAverageFactor_eq_normalizedSelfConvolution
    {h : ℝ → ℝ} (hh_meas : Measurable h) (hh_nonneg : ∀ x, 0 ≤ h x)
    (hh_bounded : Bornology.IsBounded (Set.range h)) (u : ℝ) :
    (∫ v, fixedAverageFactor h u v ∂gaussianReal 0 1) =
      normalizedSelfConvolution h u := by
  have hfixed_meas := measurable_fixedAverageFactor hh_meas u
  have hfixed_nonneg : ∀ v, 0 ≤ fixedAverageFactor h u v :=
    fixedAverageFactor_nonneg hh_nonneg u
  have hfixed_int : Integrable (fixedAverageFactor h u) (gaussianReal 0 1) :=
    integrable_of_measurable_isBounded_range hfixed_meas
      (isBounded_range_fixedAverageFactor hh_bounded u)
  rw [normalizedSelfConvolution]
  change (∫ v, fixedAverageFactor h u v ∂gaussianReal 0 1) =
    (∫⁻ v, ENNReal.ofReal (h ((u + v) / Real.sqrt 2)) *
      ENNReal.ofReal (h ((u - v) / Real.sqrt 2)) ∂gaussianReal 0 1).toReal
  have hlintegral :
      (∫⁻ v, ENNReal.ofReal (h ((u + v) / Real.sqrt 2)) *
          ENNReal.ofReal (h ((u - v) / Real.sqrt 2)) ∂gaussianReal 0 1) =
        ENNReal.ofReal (∫ v, fixedAverageFactor h u v ∂gaussianReal 0 1) := by
    rw [ofReal_integral_eq_lintegral_ofReal hfixed_int
      (Filter.Eventually.of_forall hfixed_nonneg)]
    apply lintegral_congr
    intro v
    exact (ENNReal.ofReal_mul (hh_nonneg _)).symm
  rw [hlintegral, ENNReal.toReal_ofReal (integral_nonneg hfixed_nonneg)]

private theorem integrable_coord_product
    {m : ℕ} {μ : Measure (Coord m)} [IsFiniteMeasure μ]
    (h : Fin m → ℝ → ℝ) (hh_meas : ∀ i, Measurable (h i))
    (hh_bounded : ∀ i, Bornology.IsBounded (Set.range (h i))) :
    Integrable (fun x : Coord m ↦ ∏ i, h i (x i)) μ := by
  classical
  choose C hC using fun i ↦ exists_norm_bound_of_isBounded_range_SumDifference (hh_bounded i)
  have hcoord_meas (i : Fin m) : Measurable (fun x : Coord m ↦ h i (x i)) :=
    (hh_meas i).comp (EuclideanSpace.proj (𝕜 := ℝ) i).measurable
  have hcoord_bound (i : Fin m) : ∀ x : Coord m, ‖h i (x i)‖ ≤ C i :=
    fun x ↦ hC i (x i)
  have hproduct_int_finset (s : Finset (Fin m)) :
      Integrable (fun x : Coord m ↦ ∏ i ∈ s, h i (x i)) μ := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi hs =>
        have hmul := hs.bdd_mul (hcoord_meas i).aestronglyMeasurable
          (Filter.Eventually.of_forall (hcoord_bound i))
        simpa [Finset.prod_insert hi] using hmul
  simpa using hproduct_int_finset Finset.univ

private theorem measurable_coordProduct
    {m : ℕ} (h : Fin m → ℝ → ℝ) (hh_meas : ∀ i, Measurable (h i)) :
    Measurable (coordProduct h) := by
  classical
  exact Finset.measurable_prod Finset.univ fun i _ ↦
    (hh_meas i).comp (EuclideanSpace.proj (𝕜 := ℝ) i).measurable

private theorem rotation_neg_pi_div_four_apply {m : ℕ} (p : Coord m × Coord m) :
    ContinuousLinearMap.rotation (-(Real.pi / 4)) p =
      ((Real.sqrt 2)⁻¹ • (p.1 - p.2), (Real.sqrt 2)⁻¹ • (p.1 + p.2)) := by
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsqrt_sq : Real.sqrt 2 ^ 2 = 2 := by norm_num
  have hcoef : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
    field_simp [ne_of_gt hsqrt_pos]
    nlinarith
  simp only [ContinuousLinearMap.rotation_apply, Real.cos_neg, Real.cos_pi_div_four,
    Real.sin_neg, Real.sin_pi_div_four, neg_smul, neg_neg, hcoef]
  apply Prod.ext
  · module
  · module

private theorem multivariateGaussian_prod_rotation {m : ℕ}
    (R : Matrix (Fin m) (Fin m) ℝ) :
    ((multivariateGaussian (0 : Coord m) R).prod
        (multivariateGaussian (0 : Coord m) R)).map
      (ContinuousLinearMap.rotation (-(Real.pi / 4))) =
      (multivariateGaussian (0 : Coord m) R).prod
        (multivariateGaussian (0 : Coord m) R) := by
  apply IsGaussian.map_rotation_eq_self
  simp

/-- The product of the fixed-average factors in all coordinates. -/
def sumDifferenceProduct {m : ℕ}
    (h : Fin m → ℝ → ℝ) (p : Coord m × Coord m) : ℝ :=
  ∏ i, fixedAverageFactor (h i) (p.1 i) (p.2 i)

private theorem sumDifferenceProduct_eq_rotated {m : ℕ}
    (h : Fin m → ℝ → ℝ) (p : Coord m × Coord m) :
    sumDifferenceProduct h p =
      coordProduct h (ContinuousLinearMap.rotation (-(Real.pi / 4)) p).1 *
        coordProduct h (ContinuousLinearMap.rotation (-(Real.pi / 4)) p).2 := by
  classical
  rw [rotation_neg_pi_div_four_apply]
  simp only [sumDifferenceProduct, fixedAverageFactor, coordProduct, PiLp.smul_apply,
    PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  have hsub : (Real.sqrt 2)⁻¹ * (p.1 i - p.2 i) =
      (p.1 i - p.2 i) / Real.sqrt 2 := by
    rw [div_eq_mul_inv, mul_comm]
  have hadd : (Real.sqrt 2)⁻¹ * (p.1 i + p.2 i) =
      (p.1 i + p.2 i) / Real.sqrt 2 := by
    rw [div_eq_mul_inv, mul_comm]
  rw [hsub, hadd, mul_comm]

private theorem integrable_sumDifferenceProduct
    {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) (h : Fin m → ℝ → ℝ)
    (hh_meas : ∀ i, Measurable (h i))
    (hh_bounded : ∀ i, Bornology.IsBounded (Set.range (h i))) :
    Integrable (sumDifferenceProduct h)
      ((multivariateGaussian (0 : Coord m) R).prod
        (multivariateGaussian (0 : Coord m) R)) := by
  let μ : Measure (Coord m) := multivariateGaussian (0 : Coord m) R
  let rot : Coord m × Coord m →L[ℝ] Coord m × Coord m :=
    ContinuousLinearMap.rotation (-(Real.pi / 4))
  let original : Coord m × Coord m → ℝ := fun p ↦
    coordProduct h p.1 * coordProduct h p.2
  have hcoord_int : Integrable (coordProduct h) μ :=
    integrable_coord_product h hh_meas hh_bounded
  have horiginal_int : Integrable original (μ.prod μ) := hcoord_int.mul_prod hcoord_int
  have hrot_map : (μ.prod μ).map rot = μ.prod μ := by
    simpa only [μ, rot] using multivariateGaussian_prod_rotation R
  have hrot_pres : MeasurePreserving rot (μ.prod μ) (μ.prod μ) :=
    ⟨rot.measurable, hrot_map⟩
  have hcomp := hrot_pres.integrable_comp_of_integrable horiginal_int
  have heq : sumDifferenceProduct h = original ∘ rot := by
    funext p
    simpa only [Function.comp_apply, original, rot] using
      sumDifferenceProduct_eq_rotated h p
  rw [heq]
  exact hcomp

/-- The iterated sum--difference integral is the square of the original product integral. -/
theorem integral_integral_sumDifferenceProduct_eq_sq
    {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) (h : Fin m → ℝ → ℝ)
    (hh_meas : ∀ i, Measurable (h i))
    (hh_bounded : ∀ i, Bornology.IsBounded (Set.range (h i))) :
    (∫ u, ∫ v, sumDifferenceProduct h (u, v)
        ∂multivariateGaussian (0 : Coord m) R
      ∂multivariateGaussian (0 : Coord m) R) =
      (∫ x, ∏ i, h i (x i) ∂multivariateGaussian (0 : Coord m) R) ^ 2 := by
  let μ : Measure (Coord m) := multivariateGaussian (0 : Coord m) R
  let rot : Coord m × Coord m →L[ℝ] Coord m × Coord m :=
    ContinuousLinearMap.rotation (-(Real.pi / 4))
  let original : Coord m × Coord m → ℝ := fun p ↦
    coordProduct h p.1 * coordProduct h p.2
  have horiginal_meas : Measurable original := by
    exact ((measurable_coordProduct h hh_meas).comp measurable_fst).mul
      ((measurable_coordProduct h hh_meas).comp measurable_snd)
  have hrot_map : (μ.prod μ).map rot = μ.prod μ := by
    simpa only [μ, rot] using multivariateGaussian_prod_rotation R
  have hsum_int : Integrable (sumDifferenceProduct h) (μ.prod μ) := by
    simpa only [μ] using integrable_sumDifferenceProduct R h hh_meas hh_bounded
  have hrotate_integral :
      (∫ p, original p ∂μ.prod μ) = ∫ p, sumDifferenceProduct h p ∂μ.prod μ := by
    calc
      (∫ p, original p ∂μ.prod μ) =
          ∫ p, original p ∂Measure.map rot (μ.prod μ) := by rw [hrot_map]
      _ = ∫ p, original (rot p) ∂μ.prod μ :=
        integral_map_of_stronglyMeasurable rot.measurable
          horiginal_meas.stronglyMeasurable
      _ = ∫ p, sumDifferenceProduct h p ∂μ.prod μ := by
        apply integral_congr_ae
        filter_upwards with p
        exact (sumDifferenceProduct_eq_rotated h p).symm
  calc
    (∫ u, ∫ v, sumDifferenceProduct h (u, v) ∂μ ∂μ) =
        ∫ p, sumDifferenceProduct h p ∂μ.prod μ :=
      (integral_prod (sumDifferenceProduct h) hsum_int).symm
    _ = ∫ p, original p ∂μ.prod μ := hrotate_integral.symm
    _ = (∫ x, coordProduct h x ∂μ) ^ 2 := by
      rw [integral_prod_mul]
      ring
    _ = (∫ x, ∏ i, h i (x i) ∂μ) ^ 2 := rfl

private theorem fixedAverage_pointwise_deficit
    {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) (hR : R.PosDef)
    (hdiag : ∀ i, R i i = 1) (h : Fin m → ℝ → ℝ)
    (hh_meas : ∀ i, Measurable (h i)) (hh_nonneg : ∀ i x, 0 ≤ h i x)
    (hh_bounded : ∀ i, Bornology.IsBounded (Set.range (h i)))
    (hh_lc : ∀ i, IsLogConcave (fun x ↦ ENNReal.ofReal (h i x))) (u : Coord m) :
    (∏ i, normalizedSelfConvolution (h i) (u i)) ≤
      ∫ v, sumDifferenceProduct h (u, v)
        ∂multivariateGaussian (0 : Coord m) R := by
  let g : Fin m → ℝ → ℝ := fun i ↦ fixedAverageFactor (h i) (u i)
  have hmain := even_logConcave_product_of_posDef R hR hdiag g
    (fun i ↦ measurable_fixedAverageFactor (hh_meas i) (u i))
    (fun i ↦ fixedAverageFactor_nonneg (hh_nonneg i) (u i))
    (fun i ↦ isBounded_range_fixedAverageFactor (hh_bounded i) (u i))
    (fun i ↦ fixedAverageFactor_even (h i) (u i))
    (fun i ↦ isLogConcave_fixedAverageFactor (hh_nonneg i) (hh_lc i) (u i))
  calc
    (∏ i, normalizedSelfConvolution (h i) (u i)) =
        ∏ i, ∫ v, g i v ∂gaussianReal 0 1 := by
      apply Finset.prod_congr rfl
      intro i hi
      exact (integral_fixedAverageFactor_eq_normalizedSelfConvolution
        (hh_meas i) (hh_nonneg i) (hh_bounded i) (u i)).symm
    _ ≤ ∫ v, ∏ i, g i (v i) ∂multivariateGaussian (0 : Coord m) R := hmain
    _ = ∫ v, sumDifferenceProduct h (u, v)
          ∂multivariateGaussian (0 : Coord m) R := by rfl

/-- Normalized self-convolution cannot increase the correlated product deficit. -/
theorem normalizedSelfConvolution_product_deficit_of_posDef
    {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) (hR : R.PosDef)
    (hdiag : ∀ i, R i i = 1) (h : Fin m → ℝ → ℝ)
    (hh_meas : ∀ i, Measurable (h i)) (hh_nonneg : ∀ i x, 0 ≤ h i x)
    (hh_bounded : ∀ i, Bornology.IsBounded (Set.range (h i)))
    (hh_lc : ∀ i, IsLogConcave (fun x ↦ ENNReal.ofReal (h i x))) :
    (∫ x, ∏ i, h i (x i) ∂multivariateGaussian (0 : Coord m) R) ^ 2 ≥
      ∫ u, ∏ i, normalizedSelfConvolution (h i) (u i)
        ∂multivariateGaussian (0 : Coord m) R := by
  classical
  let μ : Measure (Coord m) := multivariateGaussian (0 : Coord m) R
  let transformed : Coord m → ℝ := fun u ↦
    ∏ i, normalizedSelfConvolution (h i) (u i)
  have hsum_int : Integrable (sumDifferenceProduct h) (μ.prod μ) := by
    simpa only [μ] using integrable_sumDifferenceProduct R h hh_meas hh_bounded
  have htransformed_int : Integrable transformed μ := by
    exact integrable_coord_product
      (fun i ↦ normalizedSelfConvolution (h i))
      (fun i ↦ measurable_normalizedSelfConvolution (hh_meas i))
      (fun i ↦ isBounded_range_normalizedSelfConvolution
        (hh_nonneg i) (hh_bounded i))
  have hiterated_int :
      Integrable (fun u ↦ ∫ v, sumDifferenceProduct h (u, v) ∂μ) μ :=
    hsum_int.integral_prod_left
  have hpointwise (u : Coord m) :
      transformed u ≤ ∫ v, sumDifferenceProduct h (u, v) ∂μ := by
    simpa only [transformed, μ] using
      fixedAverage_pointwise_deficit R hR hdiag h hh_meas hh_nonneg
        hh_bounded hh_lc u
  have hmono :
      (∫ u, transformed u ∂μ) ≤
        ∫ u, ∫ v, sumDifferenceProduct h (u, v) ∂μ ∂μ :=
    integral_mono htransformed_int hiterated_int hpointwise
  calc
    (∫ u, ∏ i, normalizedSelfConvolution (h i) (u i)
        ∂multivariateGaussian (0 : Coord m) R) = ∫ u, transformed u ∂μ := rfl
    _ ≤ ∫ u, ∫ v, sumDifferenceProduct h (u, v) ∂μ ∂μ := hmono
    _ = (∫ x, ∏ i, h i (x i)
        ∂multivariateGaussian (0 : Coord m) R) ^ 2 := by
      simpa only [μ] using
        integral_integral_sumDifferenceProduct_eq_sq R h hh_meas hh_bounded

end WeakSimplex

end
end


-- ===== module Solutions.WSC.Product.CenteredProduct =====
section

/-!
# Centered log-concave product inequality

This module proves the centered product comparison for bounded log-concave factors under a
positive-definite Gaussian covariance.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace WeakSimplex

private theorem isBounded_range_const_mul
    {f : ℝ → ℝ} (hf : Bornology.IsBounded (Set.range f)) (a : ℝ) :
    Bornology.IsBounded (Set.range (fun x ↦ a * f x)) := by
  obtain ⟨C, hC⟩ := hf.exists_norm_le
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨‖a‖ * C, ?_⟩
  rintro _ ⟨x, rfl⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC _ (Set.mem_range_self x)) (norm_nonneg a)

private theorem isLogConcave_const_mul_of_nonneg
    {f : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hf : IsLogConcave (fun x ↦ ENNReal.ofReal (f x))) :
    IsLogConcave (fun x ↦ ENNReal.ofReal (a * f x)) := by
  have h := (isLogConcave_const (E := ℝ) (ENNReal.ofReal a)).mul hf
  convert h using 1
  funext x
  exact ENNReal.ofReal_mul ha

private theorem iterated_product_integral_nonneg
    {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) (h : Fin m → ℝ → ℝ)
    (hh_nonneg : ∀ i x, 0 ≤ h i x) (r : ℕ) :
    0 ≤ ∫ x, ∏ i, iteratedNormalizedSelfConvolution (h i) r (x i)
      ∂multivariateGaussian (0 : Coord m) R := by
  apply integral_nonneg
  intro x
  exact Finset.prod_nonneg fun i _ ↦
    iteratedNormalizedSelfConvolution_nonneg (hh_nonneg i) r (x i)

private theorem iterated_product_integral_le_dyadic_pow
    {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) (hR : R.PosDef)
    (hdiag : ∀ i, R i i = 1) (h : Fin m → ℝ → ℝ)
    (hh_meas : ∀ i, Measurable (h i)) (hh_nonneg : ∀ i x, 0 ≤ h i x)
    (hh_bounded : ∀ i, Bornology.IsBounded (Set.range (h i)))
    (hh_lc : ∀ i, IsLogConcave (fun x ↦ ENNReal.ofReal (h i x))) (r : ℕ) :
    (∫ x, ∏ i, iteratedNormalizedSelfConvolution (h i) r (x i)
        ∂multivariateGaussian (0 : Coord m) R) ≤
      (∫ x, ∏ i, h i (x i) ∂multivariateGaussian (0 : Coord m) R) ^ (2 ^ r) := by
  let Z : ℕ → ℝ := fun s ↦
    ∫ x, ∏ i, iteratedNormalizedSelfConvolution (h i) s (x i)
      ∂multivariateGaussian (0 : Coord m) R
  have hZ_nonneg (s : ℕ) : 0 ≤ Z s := by
    exact iterated_product_integral_nonneg R h hh_nonneg s
  have hstep (s : ℕ) : Z (s + 1) ≤ Z s ^ 2 := by
    simpa only [Z, iteratedNormalizedSelfConvolution] using
      normalizedSelfConvolution_product_deficit_of_posDef R hR hdiag
        (fun i ↦ iteratedNormalizedSelfConvolution (h i) s)
        (fun i ↦ measurable_iteratedNormalizedSelfConvolution (hh_meas i) s)
        (fun i x ↦ iteratedNormalizedSelfConvolution_nonneg (hh_nonneg i) s x)
        (fun i ↦ isBounded_range_iteratedNormalizedSelfConvolution
          (hh_nonneg i) (hh_bounded i) s)
        (fun i ↦ isLogConcave_iteratedNormalizedSelfConvolution
          (hh_meas i) (hh_nonneg i) (hh_bounded i) (hh_lc i) s)
  change Z r ≤ Z 0 ^ (2 ^ r)
  induction r with
  | zero => simp
  | succ r ih =>
      calc
        Z (r + 1) ≤ Z r ^ 2 := hstep r
        _ ≤ (Z 0 ^ (2 ^ r)) ^ 2 :=
          (sq_le_sq₀ (hZ_nonneg r) (pow_nonneg (hZ_nonneg 0) _)).2 ih
        _ = Z 0 ^ (2 ^ (r + 1)) := by rw [← pow_mul, pow_succ]

private theorem one_le_normalized_product_integral
    {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) (hR : R.PosDef)
    (hdiag : ∀ i, R i i = 1) (h : Fin m → ℝ → ℝ)
    (hh_meas : ∀ i, Measurable (h i)) (hh_nonneg : ∀ i x, 0 ≤ h i x)
    (hh_bounded : ∀ i, Bornology.IsBounded (Set.range (h i)))
    (hh_lc : ∀ i, IsLogConcave (fun x ↦ ENNReal.ofReal (h i x)))
    (hh_mass : ∀ i, ∫ x, h i x ∂gaussianReal 0 1 = 1)
    (hh_barycenter : ∀ i, ∫ x, x * h i x ∂gaussianReal 0 1 = 0) :
    1 ≤ ∫ x, ∏ i, h i (x i) ∂multivariateGaussian (0 : Coord m) R := by
  let Z : ℕ → ℝ := fun r ↦
    ∫ x, ∏ i, iteratedNormalizedSelfConvolution (h i) r (x i)
      ∂multivariateGaussian (0 : Coord m) R
  have hZ_nonneg (r : ℕ) : 0 ≤ Z r := by
    exact iterated_product_integral_nonneg R h hh_nonneg r
  have hupper (r : ℕ) : Z r ≤ Z 0 ^ (2 ^ r) := by
    exact iterated_product_integral_le_dyadic_pow R hR hdiag h hh_meas hh_nonneg
      hh_bounded hh_lc r
  obtain ⟨c, hc, hc_eventually⟩ :=
    exists_eventual_pos_lower_bound_integral_iteratedNormalizedSelfConvolution
      R hR h hh_meas hh_nonneg hh_bounded hh_mass hh_barycenter
  change 1 ≤ Z 0
  by_contra hnot
  have hlt : Z 0 < 1 := lt_of_not_ge hnot
  have hpow : Tendsto (fun r : ℕ ↦ Z 0 ^ (2 ^ r)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (hZ_nonneg 0) hlt).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 2))
  have hpow_lt : ∀ᶠ r : ℕ in atTop, Z 0 ^ (2 ^ r) < c :=
    hpow.eventually (Iio_mem_nhds hc)
  obtain ⟨r, hcr, hr⟩ := (hc_eventually.and hpow_lt).exists
  exact (not_lt_of_ge (hcr.trans (hupper r))) hr

/-- The centered product inequality for every positive-definite correlation matrix. -/
theorem centered_product_of_posDef
    {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ)
    (hR : R.PosDef) (hdiag : ∀ i, R i i = 1) :
    CenteredProductProperty R := by
  classical
  intro f hf_meas hf_nonneg hf_bounded hf_lc hf_mass_pos hf_barycenter
  let mass : Fin m → ℝ := fun i ↦ ∫ x, f i x ∂gaussianReal 0 1
  let h : Fin m → ℝ → ℝ := fun i x ↦ (mass i)⁻¹ * f i x
  have hmass_pos (i : Fin m) : 0 < mass i := hf_mass_pos i
  have hmass_ne (i : Fin m) : mass i ≠ 0 := (hmass_pos i).ne'
  have hh_meas : ∀ i, Measurable (h i) := fun i ↦ by
    exact (hf_meas i).const_mul (mass i)⁻¹
  have hh_nonneg : ∀ i x, 0 ≤ h i x := fun i x ↦ by
    exact mul_nonneg (inv_nonneg.mpr (hmass_pos i).le) (hf_nonneg i x)
  have hh_bounded : ∀ i, Bornology.IsBounded (Set.range (h i)) := fun i ↦ by
    exact isBounded_range_const_mul (hf_bounded i) (mass i)⁻¹
  have hh_lc : ∀ i, IsLogConcave (fun x ↦ ENNReal.ofReal (h i x)) := fun i ↦ by
    exact isLogConcave_const_mul_of_nonneg
      (inv_nonneg.mpr (hmass_pos i).le) (hf_lc i)
  have hh_mass : ∀ i, ∫ x, h i x ∂gaussianReal 0 1 = 1 := fun i ↦ by
    rw [show (fun x ↦ h i x) = fun x ↦ (mass i)⁻¹ * f i x by rfl, integral_const_mul]
    exact inv_mul_cancel₀ (hmass_ne i)
  have hh_barycenter : ∀ i, ∫ x, x * h i x ∂gaussianReal 0 1 = 0 := fun i ↦ by
    calc
      (∫ x, x * h i x ∂gaussianReal 0 1) =
          ∫ x, (mass i)⁻¹ * (x * f i x) ∂gaussianReal 0 1 := by
        apply integral_congr_ae
        filter_upwards with x
        simp only [h]
        ring
      _ = (mass i)⁻¹ * ∫ x, x * f i x ∂gaussianReal 0 1 := by
        rw [integral_const_mul]
      _ = 0 := by rw [hf_barycenter i, mul_zero]
  have hone : 1 ≤ ∫ x, ∏ i, h i (x i) ∂multivariateGaussian (0 : Coord m) R :=
    one_le_normalized_product_integral R hR hdiag h hh_meas hh_nonneg hh_bounded
      hh_lc hh_mass hh_barycenter
  have hprod_mass_pos : 0 < ∏ i, mass i := Finset.prod_pos fun i _ ↦ hmass_pos i
  calc
    (∏ i, ∫ x, f i x ∂gaussianReal 0 1) = ∏ i, mass i := rfl
    _ = (∏ i, mass i) * 1 := by rw [mul_one]
    _ ≤ (∏ i, mass i) *
        (∫ x, ∏ i, h i (x i) ∂multivariateGaussian (0 : Coord m) R) :=
      mul_le_mul_of_nonneg_left hone hprod_mass_pos.le
    _ = ∫ x, ∏ i, f i (x i) ∂multivariateGaussian (0 : Coord m) R := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i hi
      simp only [h]
      rw [← mul_assoc, mul_inv_cancel₀ (hmass_ne i), one_mul]

end WeakSimplex

end
end


-- ===== module Solutions.WSC.Product.ContinuousCenteredProduct =====
section

/-!
# Continuous-factor centered product inequality

This module extends the centered product comparison from positive-definite correlation matrices to
arbitrary correlation matrices when the factors are continuous.
-/

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators BoundedContinuousFunction ENNReal Topology

namespace WeakSimplex

private theorem tendsto_integral_regularizedCovariance
    {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) (hR : R.PosSemidef)
    (F : Coord m →ᵇ ℝ) :
    Tendsto
      (fun n ↦ ∫ x, F x ∂multivariateGaussian (0 : Coord m)
        (regularizedCovariance R (regularizationEpsilon n)))
      atTop
      (nhds (∫ x, F x ∂multivariateGaussian (0 : Coord m) R)) := by
  have hconv : TendstoInDistribution (fun _ : ℕ ↦ id) atTop id
      (fun n ↦ multivariateGaussian (0 : Coord m)
        (regularizedCovariance R (regularizationEpsilon n)))
      (multivariateGaussian (0 : Coord m) R) := by
    simpa only [regularizedCovariance, regularizationEpsilon] using
      tendstoInDistribution_regularized_multivariateGaussian R hR
  have ht :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv.tendsto) F
  simpa using ht

/-- The centered product theorem at singular covariance for continuous factors. -/
theorem centered_product_of_continuous
    {m : ℕ}
    (R : Matrix (Fin m) (Fin m) ℝ)
    (hR : IsCorrelation R)
    (f : Fin m → ℝ → ℝ)
    (hf_cont : ∀ i, Continuous (f i))
    (hf_meas : ∀ i, Measurable (f i))
    (hf_nonneg : ∀ i x, 0 ≤ f i x)
    (hf_bounded : ∀ i, Bornology.IsBounded (Set.range (f i)))
    (hf_lc : ∀ i, IsLogConcave (fun x ↦ ENNReal.ofReal (f i x)))
    (hf_mass_pos : ∀ i, 0 < ∫ x, f i x ∂gaussianReal 0 1)
    (hf_barycenter : ∀ i, ∫ x, x * f i x ∂gaussianReal 0 1 = 0) :
    (∏ i, ∫ x, f i x ∂gaussianReal 0 1) ≤
      ∫ x, ∏ i, f i (x i) ∂multivariateGaussian 0 R := by
  let factor : Fin m → Coord m →ᵇ ℝ := fun i ↦
    { toFun := fun x ↦ f i (x i)
      continuous_toFun := (hf_cont i).comp (EuclideanSpace.proj i).continuous
      map_bounded' := by
        obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp (hf_bounded i)
        exact ⟨C, fun x y ↦ hC (Set.mem_range_self (x i)) (Set.mem_range_self (y i))⟩ }
  let F : Coord m →ᵇ ℝ := ∏ i, factor i
  have hF_apply (x : Coord m) : F x = ∏ i, f i (x i) := by
    simp [F, factor]
  have hineq (n : ℕ) :
      (∏ i, ∫ x, f i x ∂gaussianReal 0 1) ≤
        ∫ x, F x ∂multivariateGaussian (0 : Coord m)
          (regularizedCovariance R (regularizationEpsilon n)) := by
    have hε0 := regularizationEpsilon_pos n
    have hε1 := (regularizationEpsilon_lt_one n).le
    have hcorr := regularizedCovariance_isCorrelation R hR hε0 hε1
    have h := centered_product_of_posDef
      (regularizedCovariance R (regularizationEpsilon n))
      (regularizedCovariance_posDef R hR.1 hε0 hε1) hcorr.2
      f hf_meas hf_nonneg hf_bounded hf_lc hf_mass_pos hf_barycenter
    simpa only [hF_apply] using h
  have hlim := tendsto_integral_regularizedCovariance R hR.1 F
  simpa only [hF_apply] using
    ge_of_tendsto hlim (Filter.Eventually.of_forall hineq)

end WeakSimplex

end
end


