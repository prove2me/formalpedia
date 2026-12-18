-- Prove2me | Definitions.hex_a4.hex_b8.Def_StochOptCoupling_Primitives
-- name    : StochOptCoupling_Primitives
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:10.21028+00:00
-- url     : https://prove2.me/theorems/a4b8f6a3-b45c-50a6-a682-db4572292b20
-- title:
--   Section 2 primitives: mixtures, extreme and exposed points of sets of probability measures, Dirac measures, bounded semicontinuous functions
-- statement:
--   Let $X$ be a topological space with a measurable structure and $\Delta(X)$ the set of probability measures on $X$ (Mathlib's `ProbabilityMeasure X`, with the topology of weak convergence).
--
--   - **Mixtures.** For $t\in\mathbb R$ and $\mu,\nu,\rho\in\Delta(X)$, $\rho$ is the mixture $t\mu+(1-t)\nu$ when $\rho(A)=t\mu(A)+(1-t)\nu(A)$ for every measurable $A$. Pairs and families of measures are mixed componentwise with a common weight $t$.
--   - **Convex sets and extreme points.** A set $K$ is convex if every mixture of two of its points with weight $t\in[0,1]$ lies in $K$. A point $a\in K$ is an **extreme point** of $K$ if $a=tb+(1-t)c$ with $b,c\in K$ and $t\in(0,1)$ forces $b=c=a$. This is $\operatorname{ext}(K)$ of the paper; it applies to subsets of $\Delta(X)$, of $\Delta(X)\times\Delta(X)$ and of $\Delta(X)^n$.
--   - **Exposed points.** $\nu\in K$ is **exposed by** a continuous $f:X\to\mathbb R$ if $\nu$ is the unique maximizer of $\eta\mapsto\int f\,d\eta$ over $K$, and $\nu$ is an **exposed point** of $K$ ($\nu\in\operatorname{exp}(K)$) if some continuous $f$ exposes it.
--   - $\delta_x$ is the Dirac measure at $x$, viewed as an element of $\Delta(X)$.
--   - A function $f:X\to\mathbb R$ is **bounded upper (lower) semicontinuous** if it is upper (lower) semicontinuous and $\sup_x|f(x)|<\infty$.
--   - For $K\subseteq\mathbb R^n$, the **Lebesgue measure on $K$** is Lebesgue measure restricted to $K$, viewed as a measure on $K$.
--
--   **Formalization Note.** $\Delta(X)$ is not a vector space, so convexity is expressed through the mixture relation on the underlying measures. Exposed points are taken with continuous test functions, as the paper uses them on p. 15: the continuous linear functionals of the weak-* topology are integrals of continuous functions.
-- source:
--   Frank Yang and Kai Hao Yang, Stochastic Optimization and Coupling, arXiv:2603.11448v1, Section 2, Notation, p. 10 (PDF 10)

import Mathlib

open MeasureTheory

namespace StochOptCoupling

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- `IsMix t μ ν ρ`: the probability measure `ρ` is the mixture `t μ + (1 - t) ν`, as measures
(Yang and Yang, *Stochastic Optimization and Coupling*, arXiv:2603.11448v1, Section 2, p. 11).
`Δ(X)` is not a vector space, so convex combinations of probability measures are expressed through
this relation on the underlying measures. -/
def IsMix (t : ℝ) (μ ν ρ : ProbabilityMeasure X) : Prop :=
  (ρ : Measure X) = ENNReal.ofReal t • (μ : Measure X) + ENNReal.ofReal (1 - t) • (ν : Measure X)

/-- Componentwise mixture of pairs of probability measures, `c = t a + (1 - t) b` in
`Δ(X) × Δ(X)` (used for the solution graph `G^M_f`). -/
def PairMix (t : ℝ) (a b c : ProbabilityMeasure X × ProbabilityMeasure X) : Prop :=
  IsMix t a.1 b.1 c.1 ∧ IsMix t a.2 b.2 c.2

/-- Componentwise mixture of families of probability measures indexed by `ι`
(used for chains `(μ_i)_{i=1}^n ∈ Δ(X)^n`). -/
def FamMix {ι : Type*} (t : ℝ) (a b c : ι → ProbabilityMeasure X) : Prop :=
  ∀ i, IsMix t (a i) (b i) (c i)

/-- A set `K` is convex for the mixture relation `R` (`R t a b c` means `c = t a + (1 - t) b`):
every mixture of two points of `K` with weight `t ∈ [0,1]` lies in `K`. -/
def MixConvex {α : Type*} (R : ℝ → α → α → α → Prop) (K : Set α) : Prop :=
  ∀ a ∈ K, ∀ b ∈ K, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ c, R t a b c → c ∈ K

/-- `a` is an extreme point of `K` for the mixture relation `R`: `a ∈ K` and whenever
`a = t b + (1 - t) c` with `b, c ∈ K` and `t ∈ (0,1)`, then `b = c = a` (`ext(K)`, p. 11). -/
def MixExtreme {α : Type*} (R : ℝ → α → α → α → Prop) (K : Set α) (a : α) : Prop :=
  a ∈ K ∧ ∀ b ∈ K, ∀ c ∈ K, ∀ t ∈ Set.Ioo (0 : ℝ) 1, R t b c a → b = a ∧ c = a

/-- `ν` is exposed in `K ⊆ Δ(X)` by the continuous function `f`: `ν ∈ K` is the unique maximizer of
`η ↦ ∫ f dη` over `K` (the paper's usage of exposed points, p. 15). -/
def ExposedBy (K : Set (ProbabilityMeasure X)) (f : C(X, ℝ)) (ν : ProbabilityMeasure X) : Prop :=
  ν ∈ K ∧ ∀ η ∈ K, η ≠ ν → ∫ x, f x ∂(η : Measure X) < ∫ x, f x ∂(ν : Measure X)

/-- `ν` is an exposed point of `K ⊆ Δ(X)` (`exp(K)`, p. 11): it is exposed by some continuous
function. -/
def IsExposedPt (K : Set (ProbabilityMeasure X)) (ν : ProbabilityMeasure X) : Prop :=
  ∃ f : C(X, ℝ), ExposedBy K f ν

/-- The Dirac measure `δ_x` as an element of `Δ(X)`. -/
noncomputable def diracPM (x : X) : ProbabilityMeasure X :=
  ⟨Measure.dirac x, inferInstance⟩

/-- `f` is a bounded upper semicontinuous real function (the objectives of Section 2, p. 12). -/
def IsBddUSC (f : X → ℝ) : Prop :=
  UpperSemicontinuous f ∧ ∃ B : ℝ, ∀ x, |f x| ≤ B

/-- `g` is a bounded lower semicontinuous real function (the class `C₀` of Section 4, p. 23). -/
def IsBddLSC (g : X → ℝ) : Prop :=
  LowerSemicontinuous g ∧ ∃ B : ℝ, ∀ x, |g x| ≤ B

/-- Lebesgue measure on a subset `K` of a measure space (in the paper `K ⊆ ℝⁿ`), as a measure on
the subtype `K` (the comap of `volume` along the inclusion). -/
noncomputable def lebOn {V : Type*} [MeasureSpace V] (K : Set V) : Measure K :=
  Measure.comap Subtype.val volume

end StochOptCoupling


