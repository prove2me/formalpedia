-- Prove2me | Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
-- name    : SLT_RMT_Basic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T13:27:17.775877+00:00
-- url     : https://prove2.me/theorems/37814dd0-a6a9-5824-9b2d-742415af8ee0
-- title:
--   Basic
-- statement:
--   Definitions and structural lemmas for Basic, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
namespace RMT
variable {Ω : Type*} [MeasurableSpace Ω]
def matrixOperatorNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ‖A.toEuclideanLin.toContinuousLinearMap‖
omit [MeasurableSpace Ω] in
/-- The zero-based singular values of a real matrix, as singular values of its Euclidean map. -/
def matrixSingularValue {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) : ℝ :=
  A.toEuclideanLin.singularValues k
omit [MeasurableSpace Ω] in
/-- The largest singular value `s₁(A)` of a real matrix. -/
def matrixLargestSingularValue {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  matrixSingularValue A 0
omit [MeasurableSpace Ω] in
/-- The smallest domain-indexed singular value `sₙ(A)` of an `m × n` real matrix. -/
def matrixSmallestSingularValue {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  matrixSingularValue A (n - 1)
def randomMatrix {m n : ℕ} (A : Fin m → Fin n → Ω → ℝ) (ω : Ω) :
    Matrix (Fin m) (Fin n) ℝ :=
  fun i j => A i j ω
omit [MeasurableSpace Ω] in
/-- The empirical covariance deviation `m⁻¹ AᵀA - Iₙ` appearing in HDP Theorem 4.6.1. -/
def sampleCovarianceDeviation {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ((m : ℝ)⁻¹) • (A.conjTranspose * A) - 1
omit [MeasurableSpace Ω] in
/-- Operator norm of the empirical covariance deviation `m⁻¹ AᵀA - Iₙ`. -/
def sampleCovarianceDeviationOperatorNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ℝ :=
  matrixOperatorNorm (sampleCovarianceDeviation A)
omit [MeasurableSpace Ω] in
/-- The `j`-th column of a real matrix as a Euclidean vector. -/
def matrixColumnVector {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i => A i j
omit [MeasurableSpace Ω] in
/-- The `i`-th row of a real matrix as a Euclidean vector. -/
def matrixRowVector {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j => A i j
def euclideanUnitSphere (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.sphere 0 1
def euclideanUnitBall (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.closedBall 0 1
structure MatrixBilinearNet (m n : ℕ) (ε : ℝ) where
  domainNet : Finset (EuclideanSpace ℝ (Fin n))
  codomainNet : Finset (EuclideanSpace ℝ (Fin m))
  domain_isNet : IsENet domainNet ε (euclideanUnitSphere n)
  codomain_isNet : IsENet codomainNet ε (euclideanUnitSphere m)
structure CenteredMatrixBilinearNet (m n : ℕ) (ε : ℝ) extends
    MatrixBilinearNet m n ε where
  domain_subset_unitBall : (domainNet : Set (EuclideanSpace ℝ (Fin n))) ⊆ euclideanUnitBall n
  codomain_subset_unitBall : (codomainNet : Set (EuclideanSpace ℝ (Fin m))) ⊆
    euclideanUnitBall m
omit [MeasurableSpace Ω] in
abbrev MatrixBilinearPair (m n : ℕ) :=
  EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)
omit [MeasurableSpace Ω] in
def CenteredMatrixBilinearNet.pairs {m n : ℕ} {ε : ℝ}
    (N : CenteredMatrixBilinearNet m n ε) : Finset (MatrixBilinearPair m n) :=
  N.domainNet ×ˢ N.codomainNet
omit [MeasurableSpace Ω] in
def CenteredMatrixBilinearNet.signedPairs {m n : ℕ} {ε : ℝ}
    (N : CenteredMatrixBilinearNet m n ε) : Finset (MatrixBilinearPair m n × Bool) :=
  N.pairs ×ˢ (Finset.univ : Finset Bool)
omit [MeasurableSpace Ω] in
def CenteredMatrixBilinearNet.signedDomain {m n : ℕ} {ε : ℝ}
    (N : CenteredMatrixBilinearNet m n ε) :
    Finset (EuclideanSpace ℝ (Fin n) × Bool) :=
  N.domainNet ×ˢ (Finset.univ : Finset Bool)
omit [MeasurableSpace Ω] in
def signedBilinearValue {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    MatrixBilinearPair m n × Bool → ℝ :=
  fun q =>
    if q.2 then inner ℝ (A.toEuclideanLin q.1.1) q.1.2
    else -inner ℝ (A.toEuclideanLin q.1.1) q.1.2
omit [MeasurableSpace Ω] in
def signedSampleCovarianceDeviationValue {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) × Bool → ℝ :=
  fun q =>
    let z : ℝ := (m : ℝ)⁻¹ * ‖A.toEuclideanLin q.1‖ ^ 2 - ‖q.1‖ ^ 2
    if q.2 then z else -z
def maxFamilySubGaussianPsi2Norm {ι : Type*} [Fintype ι]
    (X : ι → Ω → ℝ) (μ : Measure Ω) : ℝ := by
  classical
  exact if h : (Finset.univ : Finset ι).Nonempty then
    (Finset.univ : Finset ι).sup' h fun i => subGaussianPsi2Norm (X i) μ
  else 0
def maxMatrixEntrySubGaussianPsi2Norm {m n : ℕ}
    (A : Fin m → Fin n → Ω → ℝ) (μ : Measure Ω) : ℝ :=
  maxFamilySubGaussianPsi2Norm (fun p : Fin m × Fin n => A p.1 p.2) μ
def HasSubGaussianVectorPsi2Bound {n : ℕ} (X : Ω → EuclideanSpace ℝ (Fin n))
    (μ : Measure Ω) (K : ℝ) : Prop :=
  0 < K ∧
    ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 →
      HasSubgaussianMGF (fun ω => inner ℝ (X ω) x) ⟨K ^ 2, sq_nonneg K⟩ μ
def subGaussianVectorPsi2Norm {n : ℕ} (X : Ω → EuclideanSpace ℝ (Fin n))
    (μ : Measure Ω) : ℝ :=
  sInf {K : ℝ | HasSubGaussianVectorPsi2Bound X μ K}
def HasFiniteSubGaussianVectorPsi2Norm {n : ℕ} (X : Ω → EuclideanSpace ℝ (Fin n))
    (μ : Measure Ω) : Prop :=
  ∃ K : ℝ, HasSubGaussianVectorPsi2Bound X μ K
def randomMatrixRowVector {m n : ℕ} (A : Fin m → Fin n → Ω → ℝ) (i : Fin m) :
    Ω → EuclideanSpace ℝ (Fin n) :=
  fun ω => matrixRowVector (randomMatrix A ω) i
def maxMatrixRowSubGaussianPsi2Norm {m n : ℕ}
    (A : Fin m → Fin n → Ω → ℝ) (μ : Measure Ω) : ℝ := by
  classical
  exact if h : (Finset.univ : Finset (Fin m)).Nonempty then
    (Finset.univ : Finset (Fin m)).sup' h fun i =>
      subGaussianVectorPsi2Norm (randomMatrixRowVector A i) μ
  else 0
omit [MeasurableSpace Ω] in
abbrev UpperTriangleIndex (n : ℕ) :=
  {p : Fin n × Fin n // p.1 ≤ p.2}
omit [MeasurableSpace Ω] in
def upperTriangleQuadraticCoeff {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (p : UpperTriangleIndex n) : ℝ :=
  if p.val.1 = p.val.2 then x p.val.2 * x p.val.1
  else 2 * (x p.val.2 * x p.val.1)
omit [MeasurableSpace Ω] in
/-- A fixed explicit Hanson-Wright constant large enough for the local estimates used here. -/
def hdpHansonWrightConstant : ℝ :=
  64 * exp 1 ^ 2
omit [MeasurableSpace Ω] in
/-- The absolute constant used in the vector norm lower tail for Exercise 4.42. -/
def randomVectorLowerTailConstant : ℝ :=
  1 / (64 * hdpHansonWrightConstant * exp 1 ^ 2)
structure HasIndependentMeanZeroSubGaussianEntries {m n : ℕ}
    (A : Fin m → Fin n → Ω → ℝ) (μ : Measure Ω) : Prop where
  measurable : ∀ i j, Measurable (A i j)
  independent : iIndepFun (fun p : Fin m × Fin n => A p.1 p.2) μ
  mean_zero : ∀ i j, ∫ ω, A i j ω ∂μ = 0
  finite_psi2 : ∀ i j, HasFiniteSubGaussianPsi2Norm (A i j) μ
structure HasIndependentVarianceOneSubGaussianEntries {m n : ℕ}
    (A : Fin m → Fin n → Ω → ℝ) (μ : Measure Ω) : Prop where
  measurable : ∀ i j, Measurable (A i j)
  independent : iIndepFun (fun p : Fin m × Fin n => A p.1 p.2) μ
  finite_psi2 : ∀ i j, HasFiniteSubGaussianPsi2Norm (A i j) μ
  second_moment_one : ∀ i j, ∫ ω, (A i j ω) ^ 2 ∂μ = 1
structure HasIndependentMeanZeroSubGaussianUpperTriangle {n : ℕ}
    (A : Fin n → Fin n → Ω → ℝ) (μ : Measure Ω) : Prop where
  symmetric : ∀ ω i j, A i j ω = A j i ω
  measurable_upper : ∀ i j, i ≤ j → Measurable (A i j)
  independent_upper :
    iIndepFun (fun p : {p : Fin n × Fin n // p.1 ≤ p.2} =>
      A p.val.1 p.val.2) μ
  mean_zero_upper : ∀ i j, i ≤ j → ∫ ω, A i j ω ∂μ = 0
  finite_psi2_upper : ∀ i j, i ≤ j → HasFiniteSubGaussianPsi2Norm (A i j) μ
structure HasIndependentMeanZeroIsotropicSubGaussianRows {m n : ℕ}
    (A : Fin m → Fin n → Ω → ℝ) (μ : Measure Ω) : Prop where
  measurable : ∀ i j, Measurable (A i j)
  independent_rows : iIndepFun (fun i : Fin m => randomMatrixRowVector A i) μ
  mean_zero : ∀ i (x : EuclideanSpace ℝ (Fin n)),
    ∫ ω, inner ℝ (randomMatrixRowVector A i ω) x ∂μ = 0
  isotropic : ∀ i (x : EuclideanSpace ℝ (Fin n)),
    ∫ ω, (inner ℝ (randomMatrixRowVector A i ω) x) ^ 2 ∂μ = ‖x‖ ^ 2
  finite_row_psi2 : ∀ i, HasFiniteSubGaussianVectorPsi2Norm (randomMatrixRowVector A i) μ
omit [MeasurableSpace Ω] in
def sampleCovarianceDeviationHdpScale (m n : ℕ) (K t : ℝ) : ℝ :=
  K ^ 2 *
    (√((4 * hdpHansonWrightConstant * (17 * (n : ℝ) + t ^ 2)) / (m : ℝ)) +
      (4 * hdpHansonWrightConstant * (17 * (n : ℝ) + t ^ 2)) / (m : ℝ))
omit [MeasurableSpace Ω] in
def sampleCovarianceDeviationScaleConstant : ℝ :=
  68 * hdpHansonWrightConstant
omit [MeasurableSpace Ω] in
def twoSidedSubgaussianMatricesConstant : ℝ :=
  4 * sampleCovarianceDeviationScaleConstant
def norm_subgaussian_matrices_hdp {m n : ℕ} (A : Fin m → Fin n → Ω → ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] : Prop :=
  HasIndependentMeanZeroSubGaussianEntries A μ →
    ∃ C : ℝ, 0 < C ∧
      ∀ K : ℝ, K = maxMatrixEntrySubGaussianPsi2Norm A μ → 0 < K →
        ∀ t : ℝ, 0 < t →
          (μ {ω |
            matrixOperatorNorm (randomMatrix A ω) ≤
              C * K * (√(m : ℝ) + √(n : ℝ) + t)}).toReal ≥
            1 - 2 * exp (-(t ^ 2))
def norm_subgaussian_matrices_expectation_hdp {m n : ℕ}
    (A : Fin m → Fin n → Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] : Prop :=
  HasIndependentMeanZeroSubGaussianEntries A μ →
    ∃ C : ℝ, 0 < C ∧
      ∀ K : ℝ, K = maxMatrixEntrySubGaussianPsi2Norm A μ → 0 < K →
        ∫ ω, matrixOperatorNorm (randomMatrix A ω) ∂μ ≤
          C * K * (√(m : ℝ) + √(n : ℝ))
def norm_random_matrices_lower_bound_hdp {m n : ℕ}
    (A : Fin m → Fin n → Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] : Prop :=
  HasIndependentVarianceOneSubGaussianEntries A μ →
    ∃ c : ℝ, 0 < c ∧
      ∀ K : ℝ, K = maxMatrixEntrySubGaussianPsi2Norm A μ → 0 < K →
        ∀ t : ℝ, 0 < t →
          (μ {ω |
            (√(m : ℝ) + √(n : ℝ) - t) / 2 ≤
              matrixOperatorNorm (randomMatrix A ω)}).toReal ≥
            1 - 2 * exp (-(c * t ^ 2 / K ^ 4))
def norm_symmetric_subgaussian_matrices_hdp {n : ℕ}
    (A : Fin n → Fin n → Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] : Prop :=
  HasIndependentMeanZeroSubGaussianUpperTriangle A μ →
    ∃ C : ℝ, 0 < C ∧
      ∀ K : ℝ, K = maxMatrixEntrySubGaussianPsi2Norm A μ → 0 < K →
        ∀ t : ℝ, 0 < t →
          (μ {ω |
            matrixOperatorNorm (randomMatrix A ω) ≤
              C * K * (√(n : ℝ) + t)}).toReal ≥
            1 - 4 * exp (-(t ^ 2))
def two_sided_subgaussian_matrices_hdp {m n : ℕ}
    (A : Fin m → Fin n → Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] : Prop :=
  HasIndependentMeanZeroIsotropicSubGaussianRows A μ →
    ∃ C : ℝ, 0 < C ∧
      ∀ K : ℝ, K = maxMatrixRowSubGaussianPsi2Norm A μ → 0 < K →
        ∀ t : ℝ, 0 ≤ t →
          (μ {ω |
            √(m : ℝ) - C * K ^ 2 * (√(n : ℝ) + t) ≤
                matrixSmallestSingularValue (randomMatrix A ω) ∧
              matrixSmallestSingularValue (randomMatrix A ω) ≤
                matrixLargestSingularValue (randomMatrix A ω) ∧
              matrixLargestSingularValue (randomMatrix A ω) ≤
                √(m : ℝ) + C * K ^ 2 * (√(n : ℝ) + t)}).toReal ≥
            1 - 2 * exp (-(t ^ 2))
def two_sided_subgaussian_matrices_expectation_hdp {m n : ℕ}
    (A : Fin m → Fin n → Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] : Prop :=
  HasIndependentMeanZeroIsotropicSubGaussianRows A μ →
    ∃ C : ℝ, 0 < C ∧
      ∀ K : ℝ, K = maxMatrixRowSubGaussianPsi2Norm A μ → 0 < K →
        ∫ ω, sampleCovarianceDeviationOperatorNorm (randomMatrix A ω) ∂μ ≤
          C * K ^ 2 * (√((n : ℝ) / (m : ℝ)) + (n : ℝ) / (m : ℝ))
end RMT


