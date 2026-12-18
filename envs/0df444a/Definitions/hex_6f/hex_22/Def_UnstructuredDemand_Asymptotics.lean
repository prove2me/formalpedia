-- Prove2me | Definitions.hex_6f.hex_22.Def_UnstructuredDemand_Asymptotics
-- name    : UnstructuredDemand_Asymptotics
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:22:55.8675+00:00
-- url     : https://prove2.me/theorems/6f22450f-19f7-542e-80f4-68a53e261385
-- title:
--   Stochastic convergence, stable convergence, mixed Gaussian laws, wpa1, and finite-matrix spectral quantities
-- statement:
--   Convergence in probability and stochastic little-o on a common asymptotic probability experiment; 'with probability approaching one' as outer failure probability tending to zero; the paper's eventwise M-stable convergence (p. 35) for scalars and, through scalar projections, for vectors; ordinary convergence in distribution as the paper's special case of stable convergence relative to the trivial sigma-algebra; conditional mixed Gaussian laws with M-measurable variance or covariance; centered Gaussian laws; smoothness/moment envelopes and conditional moment and independence predicates; and the positive-definite square root, inverse square root, minimum eigenvalue, and minimum singular value conventions used by the diagnostics.
-- source:
--   arXiv:2601.05374v2, Section 6 and Appendix A, pp. 35-53 (PDF 36-54)

import Mathlib

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal Topology

namespace UnstructuredDemand

/-- A finite real vector and a finite real matrix. -/
abbrev Vec (d : ℕ) := Fin d → ℝ
abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

/-- The quadratic form `x' A x`. -/
noncomputable def quadForm {d : ℕ} (A : Mat d d) (x : Vec d) : ℝ :=
  dotProduct x (Matrix.mulVec A x)

/-- Positive definiteness of a real square matrix.  Symmetry is included, as in the
covariance/Hessian matrices in the paper. -/
def IsPositiveDefinite {d : ℕ} (A : Mat d d) : Prop :=
  A.IsHermitian ∧ ∀ x : Vec d, x ≠ 0 → 0 < quadForm A x

/-- `S` is the positive-definite square root of `A`. -/
def IsMatrixSqrt {d : ℕ} (A S : Mat d d) : Prop :=
  IsPositiveDefinite S ∧ S * S = A

/-- `R` is the inverse of the positive-definite square root of `A`. -/
def IsMatrixInvSqrt {d : ℕ} (A R : Mat d d) : Prop :=
  ∃ S : Mat d d, IsMatrixSqrt A S ∧ R * S = 1 ∧ S * R = 1

/-- The positive square root when it exists, and zero on matrices outside that domain.
Every source use is guarded by positive definiteness. -/
noncomputable def matrixSqrt {d : ℕ} (A : Mat d d) : Mat d d :=
  by
    classical
    exact if h : ∃ S : Mat d d, IsMatrixSqrt A S then Classical.choose h else 0

/-- The inverse positive square root when it exists, and zero outside that domain.
The zero fallback makes the diagnostic total at exceptional finite samples; the paper's
positive-definiteness/rank assumptions put all asymptotic uses in the intended branch. -/
noncomputable def matrixInvSqrt {d : ℕ} (A : Mat d d) : Mat d d :=
  by
    classical
    exact if h : ∃ R : Mat d d, IsMatrixInvSqrt A R then Classical.choose h else 0

/-- The bottom Rayleigh quotient.  Under positive definiteness and `0 < d`, this is the
smallest eigenvalue used in Propositions 4 and 6.  On a zero-dimensional carrier it is
defined by Lean's `sInf ∅ = 0`; all paper assumptions explicitly exclude that carrier. -/
noncomputable def minEigenvalue {d : ℕ} (A : Mat d d) : ℝ :=
  sInf {r : ℝ | ∃ x : Vec d, ‖x‖ = 1 ∧ r = quadForm A x}

/-- The least norm expansion of a rectangular matrix.  For an injective map and a
nonzero domain this is its smallest singular value. -/
noncomputable def minSingularValue {m n : ℕ} (A : Mat m n) : ℝ :=
  sInf {r : ℝ | ∃ x : Vec n, ‖x‖ = 1 ∧ r = ‖Matrix.mulVec A x‖}

/-- Genuine stochastic little-oh: `X_n / a_n → 0` in probability on the stated
common probability space.  All rates used by the paper are eventually positive. -/
def StochLittleO {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (X : ℕ → Ω → E) (a : ℕ → ℝ) : Prop :=
  TendstoInMeasure μ (fun n ω ↦ (a n)⁻¹ • X n ω) atTop (fun _ ↦ (0 : E))

/-- Coordinatewise stochastic little-oh for a finite matrix.  In finite dimensions
this is equivalent to little-oh in any matrix norm, without selecting a noncanonical
norm instance for `Matrix`. -/
def StochLittleOMatrix {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (μ : Measure Ω) (X : ℕ → Ω → Mat m n) (a : ℕ → ℝ) : Prop :=
  ∀ i j, StochLittleO μ (fun k ω ↦ X k ω i j) a

/-- Convergence in probability on the common experiment. -/
def InProbability {Ω E : Type*} [MeasurableSpace Ω] [PseudoEMetricSpace E]
    (μ : Measure Ω) (X : ℕ → Ω → E) (x : Ω → E) : Prop :=
  TendstoInMeasure μ X atTop x

/-- An event indexed by sample size holds with probability approaching one: the
(outer) probability of its failure tends to zero.  For measurable events this is
`μ {ω | P n ω} → 1`; no measurability of the event is presupposed. -/
def WithProbabilityOne {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (P : ℕ → Ω → Prop) : Prop :=
  Tendsto (fun n ↦ μ {ω | ¬ P n ω}) atTop (nhds 0)

/-- The paper's literal eventwise definition of stable convergence relative to `ℳ`:
joint CDF convergence after intersection with every `ℳ`-measurable event, at every
continuity point of the limit CDF.  `μ` is applied as an outer measure, so the
sequence itself is not required to be measurable; for measurable `X n` this is
exactly `Pr(X_n ≤ z, A) → Pr(Z ≤ z, A)`. -/
def StableInDistribution {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (ℳ : MeasurableSpace Ω) (X : ℕ → Ω → ℝ) (Z : Ω → ℝ) : Prop :=
  ℳ ≤ (inferInstance : MeasurableSpace Ω) ∧ Measurable Z ∧
    ∀ z : ℝ, ContinuousAt (fun y : ℝ ↦ μ {ω | Z ω ≤ y}) z →
      ∀ A : Set Ω, MeasurableSet[ℳ] A →
        Tendsto (fun n ↦ μ (A ∩ {ω | X n ω ≤ z})) atTop
          (nhds (μ (A ∩ {ω | Z ω ≤ z})))

/-- Multivariate stable convergence, tested on every scalar projection (the
Cramér--Wold form). -/
def StableVectorInDistribution {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (ℳ : MeasurableSpace Ω) (X : ℕ → Ω → Vec d) (Z : Ω → Vec d) : Prop :=
  ℳ ≤ (inferInstance : MeasurableSpace Ω) ∧ Measurable Z ∧
    ∀ (t : Vec d) (z : ℝ),
      ContinuousAt (fun y : ℝ ↦ μ {ω | dotProduct t (Z ω) ≤ y}) z →
      ∀ A : Set Ω, MeasurableSet[ℳ] A →
        Tendsto (fun n ↦ μ (A ∩ {ω | dotProduct t (X n ω) ≤ z})) atTop
          (nhds (μ (A ∩ {ω | dotProduct t (Z ω) ≤ z})))

/-- A centered mixed Gaussian whose conditional variance is the `ℳ`-measurable
random variable `v`.  The two conditional characteristic-function identities are
tested after restriction to every event in `ℳ`, so this records the conditional law,
not merely the unconditional Gaussian mixture. -/
def IsZeroMeanMixedGaussian {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (ℳ : MeasurableSpace Ω) (Z v : Ω → ℝ) : Prop :=
  ℳ ≤ (inferInstance : MeasurableSpace Ω) ∧ Measurable Z ∧ Measurable[ℳ] v ∧
    (∀ᵐ ω ∂μ, 0 ≤ v ω) ∧
    ∀ (A : Set Ω), MeasurableSet[ℳ] A → ∀ t : ℝ,
      (∫ ω in A, Real.cos (t * Z ω) ∂μ) =
          ∫ ω in A, Real.exp (-(v ω * t ^ 2) / 2) ∂μ ∧
      (∫ ω in A, Real.sin (t * Z ω) ∂μ) = 0

/-- Vector-valued conditional mixed Gaussian with random covariance `H`. -/
def IsZeroMeanMixedGaussianVector {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (ℳ : MeasurableSpace Ω) (Z : Ω → Vec d) (H : Ω → Mat d d) : Prop :=
  ℳ ≤ (inferInstance : MeasurableSpace Ω) ∧ Measurable Z ∧
    (∀ i j, Measurable[ℳ] (fun ω ↦ H ω i j)) ∧
    (∀ᵐ ω ∂μ, IsPositiveDefinite (H ω)) ∧
    ∀ (A : Set Ω), MeasurableSet[ℳ] A → ∀ t : Vec d,
      (∫ ω in A, Real.cos (dotProduct t (Z ω)) ∂μ) =
          ∫ ω in A, Real.exp (-(quadForm (H ω) t) / 2) ∂μ ∧
      (∫ ω in A, Real.sin (dotProduct t (Z ω)) ∂μ) = 0

/-- A centered real normal random variable with variance `v`, expressed by its
characteristic function. -/
def IsCenteredNormal {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Z : Ω → ℝ) (v : ℝ) : Prop :=
  Measurable Z ∧ 0 ≤ v ∧
    ∀ t : ℝ,
      (∫ ω, Real.cos (t * Z ω) ∂μ) = Real.exp (-(v * t ^ 2) / 2) ∧
      (∫ ω, Real.sin (t * Z ω) ∂μ) = 0

/-- A centered Gaussian vector with covariance `H`, again specified by its full
characteristic function. -/
def IsCenteredGaussianVector {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (Z : Ω → Vec d) (H : Mat d d) : Prop :=
  Measurable Z ∧ IsPositiveDefinite H ∧
    ∀ t : Vec d,
      (∫ ω, Real.cos (dotProduct t (Z ω)) ∂μ) =
          Real.exp (-(quadForm H t) / 2) ∧
      (∫ ω, Real.sin (dotProduct t (Z ω)) ∂μ) = 0

/-- Ordinary convergence in distribution, as the paper defines it (p. 35): stable
convergence relative to the trivial σ-algebra `{∅, Ω}`. -/
def InDistribution {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → Ω → ℝ) (Z : Ω → ℝ) : Prop :=
  StableInDistribution μ ⊥ X Z

/-- Vector convergence in distribution: stable convergence relative to the trivial
σ-algebra, tested on every scalar projection (Cramér--Wold). -/
def VectorInDistribution {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (X : ℕ → Ω → Vec d) (Z : Ω → Vec d) : Prop :=
  StableVectorInDistribution μ ⊥ X Z

/-- The rate `n^{-a}`.  Its value at `n = 0` is immaterial to every `atTop`
statement; paper results explicitly concern `n → ∞`. -/
noncomputable def inversePowerRate (a : ℝ) (n : ℕ) : ℝ :=
  Real.rpow (n : ℝ) (-a)

/-- A source-faithful way to package the paper's recurring twice-continuous-
differentiability and uniform moment-envelope assumption.  The same envelope bounds
the function and its first two Fréchet derivatives on `N`, and has finite `p`-moment. -/
def C2Envelope {Ω ι : Type*} [MeasurableSpace Ω] {d q : ℕ}
    (μ : Measure Ω) (N : Set (Vec d)) (f : ι → Ω → Vec d → Vec q) (p : ℝ) : Prop :=
  ∃ D : ι → Ω → ℝ, ∀ i : ι,
    Integrable (fun ω ↦ Real.rpow |D i ω| p) μ ∧
      ∀ᵐ ω ∂μ, 0 ≤ D i ω ∧ ContDiffOn ℝ 2 (f i ω) N ∧
        ∀ x ∈ N,
          ‖f i ω x‖ ≤ D i ω ∧
          ‖fderiv ℝ (f i ω) x‖ ≤ D i ω ∧
          ‖fderiv ℝ (fun y ↦ fderiv ℝ (f i ω) y) x‖ ≤ D i ω

/-- The first-order analogue used for Assumption 3(ii). -/
def C1Envelope {Ω ι : Type*} [MeasurableSpace Ω] {d q : ℕ}
    (μ : Measure Ω) (N : Set (Vec d)) (f : ι → Ω → Vec d → Vec q) (p : ℝ) : Prop :=
  ∃ D : ι → Ω → ℝ, ∀ i : ι,
    Integrable (fun ω ↦ Real.rpow |D i ω| p) μ ∧
      ∀ᵐ ω ∂μ, 0 ≤ D i ω ∧ ContDiffOn ℝ 1 (f i ω) N ∧
        ∀ x ∈ N, ‖f i ω x‖ ≤ D i ω ∧ ‖fderiv ℝ (f i ω) x‖ ≤ D i ω

/-- The conditional `p`-moment bound `E[‖X_i‖^p | ℳ] ≤ C`, expressed without
choosing a version of conditional expectation: its integral over every `ℳ`-event is
at most `C` times that event's probability. -/
def ConditionalMomentBound {Ω ι E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) (ℳ : MeasurableSpace Ω) (X : ι → Ω → E) (p C : ℝ) : Prop :=
  ℳ ≤ (inferInstance : MeasurableSpace Ω) ∧
    ∀ (i : ι) (A : Set Ω), MeasurableSet[ℳ] A →
      IntegrableOn (fun ω ↦ Real.rpow ‖X i ω‖ p) A μ ∧
      (∫ ω in A, Real.rpow ‖X i ω‖ p ∂μ) ≤ C * μ.real A

/-- Conditional independence of a family of random variables given `ℳ`, written
directly through conditional probabilities of finite intersections.  This definition
does not add a standard-Borel assumption on the sample space. -/
def ConditionallyIndependentGiven {Ω ι E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (μ : Measure Ω) (ℳ : MeasurableSpace Ω) (X : ι → Ω → E) : Prop :=
  ℳ ≤ (inferInstance : MeasurableSpace Ω) ∧
    ∀ (s : Finset ι) (B : ι → Set E), (∀ i ∈ s, MeasurableSet (B i)) →
      μ⟦{ω | ∀ i ∈ s, X i ω ∈ B i} | ℳ⟧ =ᵐ[μ]
        (fun ω ↦ ∏ i ∈ s, (μ⟦{ω' | X i ω' ∈ B i} | ℳ⟧) ω)

end UnstructuredDemand


