-- Prove2me | Definitions.hex_f2.hex_c2.Def_UnstructuredDemand_Asymptotics_v2
-- name    : UnstructuredDemand_Asymptotics_v2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T16:40:09.698477+00:00
-- url     : https://prove2.me/theorems/f2c22657-18c7-5dbe-82a9-e59dc78cb8f5
-- title:
--   Stable convergence and mixed Gaussian limits with the limit measurable for the ambient σ-algebra; Euclidean norm and $\lambda_{\min}$
-- statement:
--   Corrected forms of the limit notions of Section 6 on a probability space $(\Omega,\mathcal F,\mu)$ with a conditioning σ-algebra $\mathcal M\subseteq\mathcal F$, together with the Euclidean quantities used by the $LM_1$ diagnostics.
--
--   1. **Stable convergence** (`StableInDistribution_v2`): $X_n\to Z$ ($\mathcal M$-stably) if $\mathcal M\subseteq\mathcal F$, $Z$ is $\mathcal F$-measurable, and $\Pr(X_n\le z,\,A)\to\Pr(Z\le z,\,A)$ for every $A\in\mathcal M$ and every continuity point $z$ of the distribution function of $Z$. Probabilities of events defined by $X_n$ are outer probabilities, so $X_n$ need not be measurable. `StableVectorInDistribution_v2` is the vector version, tested on every scalar projection $t'X_n$ (Cramér–Wold).
--   2. **Convergence in distribution** (`InDistribution_v2`, `VectorInDistribution_v2`): stable convergence relative to the trivial σ-algebra $\{\emptyset,\Omega\}$, as the paper defines it.
--   3. **Centered mixed Gaussian** (`IsZeroMeanMixedGaussian_v2`): $Z$ is $\mathcal F$-measurable, $v$ is $\mathcal M$-measurable with $v\ge0$ almost surely, and conditionally on $\mathcal M$ the law of $Z$ is $N(0,v)$: for every $A\in\mathcal M$ and $t\in\mathbb R$, $E[\cos(tZ)1_A]=E[e^{-vt^2/2}1_A]$ and $E[\sin(tZ)1_A]=0$. `IsZeroMeanMixedGaussianVector_v2` is the vector version with an $\mathcal M$-measurable, almost surely positive definite random covariance $H$: $E[\cos(t'Z)1_A]=E[e^{-t'Ht/2}1_A]$ and $E[\sin(t'Z)1_A]=0$.
--   4. **Euclidean norm** (`euclNorm`): $\|x\|_2=\sqrt{x'x}$ for $x\in\mathbb R^d$.
--   5. **Smallest eigenvalue** (`minEigenvalue_v2`): $\lambda_{\min}(A)=\inf\{x'Ax:\|x\|_2=1\}$, which is the smallest eigenvalue of a symmetric $A$ when $d>0$ (and $0$ by convention when $d=0$).
--
--   **Formalization Note.** These replace `StableInDistribution`, `StableVectorInDistribution`, `InDistribution`, `VectorInDistribution`, `IsZeroMeanMixedGaussian`, `IsZeroMeanMixedGaussianVector` and `minEigenvalue` of `Def_UnstructuredDemand_Asymptotics`. There $\mathcal M$ is an explicit argument of type `MeasurableSpace Ω`, which Lean treats as a local instance, so `Measurable Z` meant $\mathcal M$-measurability of the limit and `ℳ ≤ inferInstance` meant $\mathcal M\le\mathcal M$; here the ambient σ-algebra is named and used explicitly. The old `minEigenvalue` and the norm `‖·‖` of `Fin d → ℝ` use the sup norm; the paper's norms are Euclidean. All other objects of that file are reused unchanged.
-- source:
--   Christensen and Compiani, From Unstructured Data to Demand Counterfactuals: Theory and Practice, arXiv:2601.05374v2, Section 6, p. 35 (PDF 36); Propositions 4 and 6, pp. 38 and 40 (PDF 39 and 41)

import Mathlib
import Definitions.hex_6f.hex_22.Def_UnstructuredDemand_Asymptotics

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal Topology

/-!
# Stable convergence, mixed Gaussian limits and Euclidean matrix quantities (corrected)

Christensen and Compiani, From Unstructured Data to Demand Counterfactuals: Theory and
Practice, arXiv:2601.05374v2: stable convergence, p. 35 (PDF 36); the Euclidean norm and
`λ_min` of Propositions 4 and 6, pp. 38 and 40 (PDF 39 and 41).

`Def_UnstructuredDemand_Asymptotics` takes the conditioning σ-algebra `ℳ` as an explicit
argument.  A local variable of class type is a local instance in Lean 4, so inside those
definitions `Measurable Z` means `ℳ`-measurability of the limit `Z`, and
`ℳ ≤ (inferInstance : MeasurableSpace Ω)` is `ℳ ≤ ℳ`.  The definitions below name the ambient
σ-algebra `mΩ` and refer to it explicitly.  They also provide the Euclidean norm of a vector
`Fin d → ℝ` (whose default norm in Mathlib is the sup norm) and the smallest eigenvalue taken
over the Euclidean unit sphere.
-/

namespace UnstructuredDemand

/-- The paper's eventwise definition of stable convergence relative to `ℳ` (p. 35):
`Pr(X_n ≤ z, A) → Pr(Z ≤ z, A)` for every `ℳ`-measurable event `A` and every continuity
point `z` of the distribution function of `Z`.  The limit `Z` is measurable for the ambient
σ-algebra `mΩ`, and `ℳ ≤ mΩ`.  `μ` is applied as an outer measure to events defined by `X n`,
so the sequence is not required to be measurable. -/
def StableInDistribution_v2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : @Measure Ω mΩ) (ℳ : MeasurableSpace Ω) (X : ℕ → Ω → ℝ) (Z : Ω → ℝ) : Prop :=
  ℳ ≤ mΩ ∧ @Measurable Ω ℝ mΩ _ Z ∧
    ∀ z : ℝ, ContinuousAt (fun y : ℝ ↦ μ {ω | Z ω ≤ y}) z →
      ∀ A : Set Ω, MeasurableSet[ℳ] A →
        Tendsto (fun n ↦ μ (A ∩ {ω | X n ω ≤ z})) atTop
          (nhds (μ (A ∩ {ω | Z ω ≤ z})))

/-- Multivariate stable convergence, tested on every scalar projection (the Cramér–Wold
form), with the limit measurable for the ambient σ-algebra `mΩ`. -/
def StableVectorInDistribution_v2 {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}
    (μ : @Measure Ω mΩ) (ℳ : MeasurableSpace Ω) (X : ℕ → Ω → Vec d) (Z : Ω → Vec d) : Prop :=
  ℳ ≤ mΩ ∧ @Measurable Ω (Vec d) mΩ _ Z ∧
    ∀ (t : Vec d) (z : ℝ),
      ContinuousAt (fun y : ℝ ↦ μ {ω | dotProduct t (Z ω) ≤ y}) z →
      ∀ A : Set Ω, MeasurableSet[ℳ] A →
        Tendsto (fun n ↦ μ (A ∩ {ω | dotProduct t (X n ω) ≤ z})) atTop
          (nhds (μ (A ∩ {ω | dotProduct t (Z ω) ≤ z})))

/-- A centered mixed Gaussian: `Z` is measurable for the ambient σ-algebra `mΩ`, and
conditionally on `ℳ ≤ mΩ` it is `N(0, v)` with `v` an `ℳ`-measurable, almost surely
nonnegative random variance.  The conditional law is recorded by the conditional
characteristic function, tested on every event of `ℳ`:
`E[cos(tZ) 1_A] = E[exp(-v t²/2) 1_A]` and `E[sin(tZ) 1_A] = 0`. -/
def IsZeroMeanMixedGaussian_v2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : @Measure Ω mΩ) (ℳ : MeasurableSpace Ω) (Z v : Ω → ℝ) : Prop :=
  ℳ ≤ mΩ ∧ @Measurable Ω ℝ mΩ _ Z ∧ @Measurable Ω ℝ ℳ _ v ∧
    (∀ᵐ ω ∂μ, 0 ≤ v ω) ∧
    ∀ (A : Set Ω), MeasurableSet[ℳ] A → ∀ t : ℝ,
      (∫ ω in A, Real.cos (t * Z ω) ∂μ) =
          ∫ ω in A, Real.exp (-(v ω * t ^ 2) / 2) ∂μ ∧
      (∫ ω in A, Real.sin (t * Z ω) ∂μ) = 0

/-- Vector-valued conditional mixed Gaussian with `ℳ`-measurable random covariance `H`,
with `Z` measurable for the ambient σ-algebra `mΩ`. -/
def IsZeroMeanMixedGaussianVector_v2 {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}
    (μ : @Measure Ω mΩ) (ℳ : MeasurableSpace Ω) (Z : Ω → Vec d) (H : Ω → Mat d d) : Prop :=
  ℳ ≤ mΩ ∧ @Measurable Ω (Vec d) mΩ _ Z ∧
    (∀ i j, @Measurable Ω ℝ ℳ _ (fun ω ↦ H ω i j)) ∧
    (∀ᵐ ω ∂μ, IsPositiveDefinite (H ω)) ∧
    ∀ (A : Set Ω), MeasurableSet[ℳ] A → ∀ t : Vec d,
      (∫ ω in A, Real.cos (dotProduct t (Z ω)) ∂μ) =
          ∫ ω in A, Real.exp (-(quadForm (H ω) t) / 2) ∂μ ∧
      (∫ ω in A, Real.sin (dotProduct t (Z ω)) ∂μ) = 0

/-- Ordinary convergence in distribution, as the paper defines it (p. 35): stable
convergence relative to the trivial σ-algebra `{∅, Ω}`. -/
def InDistribution_v2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : @Measure Ω mΩ) (X : ℕ → Ω → ℝ) (Z : Ω → ℝ) : Prop :=
  StableInDistribution_v2 μ ⊥ X Z

/-- Vector convergence in distribution: stable convergence relative to the trivial
σ-algebra, tested on every scalar projection (Cramér–Wold). -/
def VectorInDistribution_v2 {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}
    (μ : @Measure Ω mΩ) (X : ℕ → Ω → Vec d) (Z : Ω → Vec d) : Prop :=
  StableVectorInDistribution_v2 μ ⊥ X Z

/-- The Euclidean norm `‖x‖₂ = √(x'x)` of a finite real vector.  (The default norm on
`Fin d → ℝ` is the sup norm.) -/
noncomputable def euclNorm {d : ℕ} (x : Vec d) : ℝ :=
  Real.sqrt (dotProduct x x)

/-- The smallest value of the quadratic form `x'Ax` on the Euclidean unit sphere.  For a
symmetric matrix and `0 < d` this is the smallest eigenvalue `λ_min(A)` used in
Propositions 4 and 6.  On a zero-dimensional carrier it is `sInf ∅ = 0`. -/
noncomputable def minEigenvalue_v2 {d : ℕ} (A : Mat d d) : ℝ :=
  sInf {r : ℝ | ∃ x : Vec d, euclNorm x = 1 ∧ r = quadForm A x}

end UnstructuredDemand


