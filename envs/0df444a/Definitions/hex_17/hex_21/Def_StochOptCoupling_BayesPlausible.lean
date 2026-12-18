-- Prove2me | Definitions.hex_17.hex_21.Def_StochOptCoupling_BayesPlausible
-- name    : StochOptCoupling_BayesPlausible
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:20.69549+00:00
-- url     : https://prove2.me/theorems/172168d5-22dd-511c-a316-ce23545100e9
-- title:
--   Section 4.1.1: convex test functions on beliefs, Bayes plausibility, martingale kernels and the Blackwell order
-- statement:
--   Let $\Omega$ be a compact Polish state space and $X=\Delta(\Omega)$ the space of beliefs.
--
--   - The **convex test functions** are the bounded lower semicontinuous $g:\Delta(\Omega)\to\mathbb R$ with $g(tx+(1-t)y)\le tg(x)+(1-t)g(y)$ for all beliefs $x,y$ and $t\in[0,1]$.
--   - An order $\preceq$ on $\Delta(\Delta(\Omega))$ is **Bayes-plausible** if $\mu\preceq\nu$ implies that $\mu$ and $\nu$ have the same barycenter: $\int x(A)\,\mu(dx)=\int x(A)\,\nu(dx)$ for every measurable $A\subseteq\Omega$.
--   - A measurable Markov kernel $P$ on $\Delta(\Omega)$ is a **martingale kernel** if the barycenter of $P(\cdot\mid x)$ is $x$: $\int y(A)\,P(dy\mid x)=x(A)$ for every belief $x$ and measurable $A$.
--   - The **Blackwell order** is $\preceq_C$ for $C$ the convex test functions: $\mu\preceq\nu$ iff $\int g\,d\mu\le\int g\,d\nu$ for every bounded lower semicontinuous convex $g$.
--
--   **Formalization Note.** The paper defines barycenters by the Pettis integral of the identity on $\Delta(\Omega)$. That integral is the measure $A\mapsto\int x(A)\,\mu(dx)$, so equal barycenters means equality on every measurable set.
-- source:
--   Frank Yang and Kai Hao Yang, Stochastic Optimization and Coupling, arXiv:2603.11448v1, Section 4.1.1, p. 27 (PDF 27)

import Mathlib
import Definitions.hex_a4.hex_b8.Def_StochOptCoupling_Primitives
import Definitions.hex_3b.hex_bf.Def_StochOptCoupling_BlackwellPairs

open MeasureTheory ProbabilityTheory

namespace StochOptCoupling

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]

/-- The convex test functions on the belief space `X = Δ(Ω)` (Section 4.1.1, p. 27): bounded lower
semicontinuous functions `g` on `Δ(Ω)` with `g(t x + (1 - t) y) ≤ t g(x) + (1 - t) g(y)` for all
beliefs `x, y` and `t ∈ [0,1]`. -/
def convexTests : Set (ProbabilityMeasure Ω → ℝ) :=
  {g | IsBddLSC g ∧ ∀ x y z : ProbabilityMeasure Ω, ∀ t ∈ Set.Icc (0 : ℝ) 1, IsMix t x y z →
    g z ≤ t * g x + (1 - t) * g y}

/-- Bayes plausibility (p. 27): `μ ⪯ ν` implies that `μ` and `ν` have the same barycenter. The
barycenter of a belief distribution `μ ∈ Δ(Δ(Ω))` is the measure `A ↦ ∫ x(A) μ(dx)` on `Ω` (the Pettis
integral of the identity), so equal barycenters means equal values on every measurable `A ⊆ Ω`. -/
def IsBayesPlausible
    (R : ProbabilityMeasure (ProbabilityMeasure Ω) → ProbabilityMeasure (ProbabilityMeasure Ω) → Prop) :
    Prop :=
  ∀ μ ν, R μ ν → ∀ A : Set Ω, MeasurableSet A →
    ∫ x, (x : Measure Ω).real A ∂(μ : Measure (ProbabilityMeasure Ω)) =
      ∫ x, (x : Measure Ω).real A ∂(ν : Measure (ProbabilityMeasure Ω))

/-- Martingale kernels on `X = Δ(Ω)` (p. 27): measurable Markov kernels `P` such that the barycenter
of `P(·|x)` is `x` for every belief `x`. -/
def martingaleKernels : Set (Kernel (ProbabilityMeasure Ω) (ProbabilityMeasure Ω)) :=
  {P | IsMarkovKernel P ∧ ∀ x : ProbabilityMeasure Ω, ∀ A : Set Ω, MeasurableSet A →
    ∫ y, (y : Measure Ω).real A ∂(P x) = (x : Measure Ω).real A}

/-- The Blackwell order on belief distributions (p. 27): `μ ⪯ ν` iff `∫ g dμ ≤ ∫ g dν` for all
bounded lower semicontinuous convex `g` (`ν` Blackwell-dominates `μ`). -/
def BlackwellLE (μ ν : ProbabilityMeasure (ProbabilityMeasure Ω)) : Prop :=
  ValueLE convexTests μ ν

end StochOptCoupling


