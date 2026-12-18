-- Prove2me | Definitions.hex_68.hex_62.Def_StochOptCoupling_StochOpt
-- name    : StochOptCoupling_StochOpt
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:38.000502+00:00
-- url     : https://prove2.me/theorems/6862a283-c19d-524b-8276-f2a27a6aeeab
-- title:
--   Section 2-3: value function, solution correspondence, solution graph, trapezoid graph property, nested optimization, uniquely rationalized pairs, chains
-- statement:
--   Let $X$ be a compact Polish space, $C$ a test cone and $f:X\to\mathbb R$ a bounded upper semicontinuous objective.
--
--   - **Value function (p. 12).** $V^\star_f(\mu)=\max\{\int f\,d\nu:\nu\preceq_C\mu\}$, written as the supremum of these values. The set is nonempty since $\mu\preceq_C\mu$, and bounded since $f$ is bounded.
--   - **Solution correspondence.** $X^\star_f(\mu)$ is the set of $\nu\preceq_C\mu$ that maximize $\int f\,d\nu$ over the orbit of $\mu$.
--   - **Solution graph.** For $M\subseteq\Delta(X)$, $G^M_f=\{(\mu,\nu):\mu\in M,\ \nu\in X^\star_f(\mu)\}$.
--   - **Affinity.** $V:\Delta(X)\to\mathbb R$ is affine if $V(t\mu+(1-t)\mu')=tV(\mu)+(1-t)V(\mu')$ for all $\mu,\mu'$ and $t\in[0,1]$.
--   - **Trapezoid graph property.** For every closed convex $M\subseteq\Delta(X)$: (i) $G^M_f$ is convex; (ii) $\operatorname{ext}(G^M_f)=\{(\mu,\nu):\mu\in\operatorname{ext}(M),\ \nu\in\operatorname{ext}(X^\star_f(\mu))\}$.
--   - **Nested optimization (p. 13).** $W$ is quasi-convex on $G\subseteq\Delta(X)^2$ if $W(c)\le\max\{W(a),W(b)\}$ whenever $c\in G$ is a mixture of $a,b\in G$. A pair $p$ solves the nested problem if $p\in G^M_f$ and $W(q)\le W(p)$ for all $q\in G^M_f$.
--   - **Uniquely rationalized pairs (p. 18).** A measurable Markov kernel $P$ is order-preserving for $(\mu,\nu)$ if $\nu=P*\mu$ and $P(\cdot\mid x)\preceq_C\delta_x$ for $\mu$-a.e. $x$. The pair $(\mu,\nu)$ is uniquely rationalized by $P$ if $P$ is such a kernel and every other such kernel agrees with $P$ for $\mu$-a.e. $x$.
--   - **Chains (Corollary 2).** For $M\subseteq\Delta(X)$ and $n\in\mathbb N$, the chains of length $n+1$ are the families $(\tilde\mu_0,\dots,\tilde\mu_n)\in M^{n+1}$ with $\tilde\mu_{i+1}\preceq_C\tilde\mu_i$.
-- source:
--   Frank Yang and Kai Hao Yang, Stochastic Optimization and Coupling, arXiv:2603.11448v1, Section 2 and Section 3.1, p. 12 (PDF 12)

import Mathlib
import Definitions.hex_a4.hex_b8.Def_StochOptCoupling_Primitives
import Definitions.hex_eb.hex_bc.Def_StochOptCoupling_TestCone

open MeasureTheory ProbabilityTheory

namespace StochOptCoupling

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- The value function of (Optimization) (p. 12): `V⋆_f(μ) = max {∫ f dν : ν ⪯_C μ}`, written as
the supremum of the (nonempty, and for bounded `f` bounded) set of values. -/
noncomputable def valueFn (C : Set (X → ℝ)) (f : X → ℝ) (μ : ProbabilityMeasure X) : ℝ :=
  sSup ((fun ν : ProbabilityMeasure X => ∫ x, f x ∂(ν : Measure X)) '' orbit C μ)

/-- The solution correspondence (p. 12): `X⋆_f(μ)`, the maximizers of `∫ f dν` over `ν ⪯_C μ`. -/
def solSet (C : Set (X → ℝ)) (f : X → ℝ) (μ : ProbabilityMeasure X) :
    Set (ProbabilityMeasure X) :=
  {ν | ν ∈ orbit C μ ∧ ∀ η ∈ orbit C μ, ∫ x, f x ∂(η : Measure X) ≤ ∫ x, f x ∂(ν : Measure X)}

/-- The solution graph (p. 12): `G^M_f = {(μ, ν) : μ ∈ M, ν ∈ X⋆_f(μ)} ⊆ Δ(X) × Δ(X)`. -/
def solGraph (C : Set (X → ℝ)) (f : X → ℝ) (M : Set (ProbabilityMeasure X)) :
    Set (ProbabilityMeasure X × ProbabilityMeasure X) :=
  {p | p.1 ∈ M ∧ p.2 ∈ solSet C f p.1}

/-- A function on `Δ(X)` is (mixture-)affine: `V(t μ + (1 - t) μ') = t V(μ) + (1 - t) V(μ')` for
every `t ∈ [0,1]`. -/
def IsMixAffine (V : ProbabilityMeasure X → ℝ) : Prop :=
  ∀ μ μ' ρ : ProbabilityMeasure X, ∀ t ∈ Set.Icc (0 : ℝ) 1, IsMix t μ μ' ρ →
    V ρ = t * V μ + (1 - t) * V μ'

/-- The trapezoid graph property (p. 12): for every closed convex `M ⊆ Δ(X)`, (i) `G^M_f` is convex
and (ii) `ext(G^M_f) = {(μ, ν) : μ ∈ ext(M), ν ∈ ext(X⋆_f(μ))}`. -/
def HasTrapezoidGraph (C : Set (X → ℝ)) (f : X → ℝ) : Prop :=
  ∀ M : Set (ProbabilityMeasure X), IsClosed M → MixConvex IsMix M →
    MixConvex PairMix (solGraph C f M) ∧
      {p | MixExtreme PairMix (solGraph C f M) p} =
        {p | MixExtreme IsMix M p.1 ∧ MixExtreme IsMix (solSet C f p.1) p.2}

/-- `W` is quasi-convex on `G ⊆ Δ(X) × Δ(X)`: `W(c) ≤ max (W a) (W b)` whenever `c ∈ G` is a mixture
of `a, b ∈ G`. -/
def QuasiconvexOnPairs (G : Set (ProbabilityMeasure X × ProbabilityMeasure X))
    (W : ProbabilityMeasure X × ProbabilityMeasure X → ℝ) : Prop :=
  ∀ a ∈ G, ∀ b ∈ G, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ c ∈ G, PairMix t a b c → W c ≤ max (W a) (W b)

/-- `p` solves (Nested Optimization) (p. 13): `p ∈ G^M_f` maximizes `W` over `G^M_f`. -/
def IsNestedSolution (C : Set (X → ℝ)) (f : X → ℝ) (M : Set (ProbabilityMeasure X))
    (W : ProbabilityMeasure X × ProbabilityMeasure X → ℝ)
    (p : ProbabilityMeasure X × ProbabilityMeasure X) : Prop :=
  p ∈ solGraph C f M ∧ ∀ q ∈ solGraph C f M, W q ≤ W p

/-- `P` is an order-preserving kernel for the pair `(μ, ν)` (p. 18): a measurable Markov kernel
with `ν = P ∗ μ` and `P ∗ δ_x ⪯_C δ_x` for `μ`-a.e. `x`. -/
def IsOrderPreservingKernelFor (C : Set (X → ℝ)) (μ ν : ProbabilityMeasure X) (P : Kernel X X) :
    Prop :=
  IsMarkovKernel P ∧ (ν : Measure X) = P ∘ₘ (μ : Measure X) ∧
    ∀ᵐ x ∂(μ : Measure X), StochLE C (P x) (Measure.dirac x)

/-- `(μ, ν)` is uniquely rationalized by `P` (p. 18): `P` is an order-preserving kernel for
`(μ, ν)` and every order-preserving kernel for `(μ, ν)` agrees with `P` `μ`-a.e. -/
def UniquelyRationalizedBy (C : Set (X → ℝ)) (μ ν : ProbabilityMeasure X) (P : Kernel X X) :
    Prop :=
  IsOrderPreservingKernelFor C μ ν P ∧
    ∀ P' : Kernel X X, IsOrderPreservingKernelFor C μ ν P' → ∀ᵐ x ∂(μ : Measure X), P' x = P x

/-- The set of `⪯_C`-chains in `M` of length `n + 1` (Corollary 2, p. 17):
`{(μ̃_i)_{i=0}^{n} ∈ M^{n+1} : μ̃_{i+1} ⪯_C μ̃_i}`. -/
def chainSet (C : Set (X → ℝ)) (M : Set (ProbabilityMeasure X)) (n : ℕ) :
    Set (Fin (n + 1) → ProbabilityMeasure X) :=
  {m | (∀ i, m i ∈ M) ∧ ∀ i : Fin n, StochLE C (m i.succ : Measure X) (m i.castSucc : Measure X)}

end StochOptCoupling


