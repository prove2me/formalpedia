-- Prove2me | Definitions.hex_eb.hex_bc.Def_StochOptCoupling_TestCone
-- name    : StochOptCoupling_TestCone
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:44.091794+00:00
-- url     : https://prove2.me/theorems/ebbc94b5-0333-5bc8-b3d3-44560a6874ae
-- title:
--   Section 2: test cones (i)-(iv), min-closure, the integral stochastic order, orbits, the C-envelope and order-preserving couplings
-- statement:
--   Let $X$ be a compact Polish space and $C$ a set of functions $X\to\mathbb R$.
--
--   - **Standing assumptions (p. 11).** $C$ is a convex cone of bounded upper semicontinuous functions ($g+h\in C$ and $cg\in C$ for $g,h\in C$, $c\ge0$) such that (i) $C\cap C(X)$ is closed under uniform limits; (ii) $C$ contains all constant functions; (iii) every $g\in C$ is the pointwise limit of a decreasing sequence of continuous functions in $C$; (iv) $C$ is closed under bounded decreasing pointwise limits: if $g_n\in C$ decrease pointwise to a bounded $g$, then $g\in C$.
--   - **Min-closure.** $C$ is min-closed if $\min\{g_1,g_2\}\in C$ for all $g_1,g_2\in C$.
--   - **Integral stochastic order.** $\nu\preceq_C\mu$ if $\int g\,d\nu\le\int g\,d\mu$ for every $g\in C$. The orbit of $\mu$ is $K_\mu=\{\nu\in\Delta(X):\nu\preceq_C\mu\}$.
--   - **$C$-envelope.** For $f:X\to\mathbb R$, $\bar f(x)=\inf\{g(x):g\in C,\ g\ge f\}$.
--   - **Order-preserving couplings.** $\preceq_C$ admits order-preserving couplings if for all $\mu,\nu\in\Delta(X)$ with $\nu\preceq_C\mu$ there is a measurable Markov kernel $P$ with $\nu=P*\mu$ (that is, $\nu(A)=\int P(A\mid y)\,\mu(dy)$) and $P(\cdot\mid x)\preceq_C\delta_x$ for every $x\in X$.
--
--   **Formalization Note.** The order is defined for arbitrary measures, so that it applies to the kernel values $P(\cdot\mid x)=P*\delta_x$. Condition (iv) asks that the limit be a bounded function. For a decreasing sequence whose first term is bounded, this is the same as a uniform bound on the sequence. The envelope is the infimum of a set of reals. When $f$ is bounded and $C$ contains the constants, this set is nonempty and bounded below by $f(x)$.
-- source:
--   Frank Yang and Kai Hao Yang, Stochastic Optimization and Coupling, arXiv:2603.11448v1, Section 2, Integral Stochastic Orders, p. 11 (PDF 11)

import Mathlib
import Definitions.hex_a4.hex_b8.Def_StochOptCoupling_Primitives

open MeasureTheory ProbabilityTheory Filter Topology

namespace StochOptCoupling

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- The standing assumptions of Section 2 on the test cone `C` (arXiv:2603.11448v1, p. 11 and
footnotes 6-7): `C` is a convex cone of bounded upper semicontinuous functions such that
(i) `C ∩ C(X)` is sup-norm closed, (ii) `C` contains all constants, (iii) every `g ∈ C` is the
pointwise limit of a decreasing sequence in `C ∩ C(X)`, and (iv) `C` is closed under bounded
decreasing pointwise limits. -/
structure IsTestCone (C : Set (X → ℝ)) : Prop where
  bddUSC : ∀ g ∈ C, IsBddUSC g
  add_mem : ∀ g ∈ C, ∀ h ∈ C, g + h ∈ C
  smul_mem : ∀ g ∈ C, ∀ c : ℝ, 0 ≤ c → c • g ∈ C
  /-- (i) `C ∩ C(X)` is closed under uniform limits. -/
  closed_cont : ∀ (u : ℕ → X → ℝ) (g : X → ℝ), (∀ n, u n ∈ C ∧ Continuous (u n)) →
    TendstoUniformly u g atTop → g ∈ C
  /-- (ii) all constants. -/
  const_mem : ∀ c : ℝ, (fun _ => c) ∈ C
  /-- (iii) continuous approximation from above. -/
  approx_above : ∀ g ∈ C, ∃ u : ℕ → X → ℝ, (∀ n, u n ∈ C ∧ Continuous (u n)) ∧ Antitone u ∧
    ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (g x))
  /-- (iv) closed under bounded decreasing pointwise limits. -/
  closed_dec : ∀ (u : ℕ → X → ℝ) (g : X → ℝ), (∀ n, u n ∈ C) → Antitone u →
    (∃ B : ℝ, ∀ x, |g x| ≤ B) → (∀ x, Tendsto (fun n => u n x) atTop (𝓝 (g x))) → g ∈ C

/-- Min-closure (p. 11): `min g₁ g₂ ∈ C` for all `g₁, g₂ ∈ C`. -/
def MinClosed (C : Set (X → ℝ)) : Prop :=
  ∀ g₁ ∈ C, ∀ g₂ ∈ C, (fun x => min (g₁ x) (g₂ x)) ∈ C

/-- The integral stochastic order of Section 2 (p. 11): `ν ⪯_C μ` iff `∫ g dν ≤ ∫ g dμ` for every
`g ∈ C`. Stated for measures so that it applies to kernel values `P(·|x)` and to `δ_x`. -/
def StochLE (C : Set (X → ℝ)) (ν μ : Measure X) : Prop :=
  ∀ g ∈ C, ∫ x, g x ∂ν ≤ ∫ x, g x ∂μ

/-- The stochastic orbit `K_μ = {ν ∈ Δ(X) : ν ⪯_C μ}` (pp. 12, 15). -/
def orbit (C : Set (X → ℝ)) (μ : ProbabilityMeasure X) : Set (ProbabilityMeasure X) :=
  {ν | StochLE C (ν : Measure X) (μ : Measure X)}

/-- The `C`-envelope of `f` (p. 11): `f̄(x) = inf {g(x) : g ∈ C, g ≥ f}`. -/
noncomputable def envelope (C : Set (X → ℝ)) (f : X → ℝ) (x : X) : ℝ :=
  sInf ((fun g : X → ℝ => g x) '' {g | g ∈ C ∧ f ≤ g})

/-- `⪯_C` admits order-preserving couplings (p. 12): for every `ν ⪯_C μ` there is a measurable
Markov kernel `P` with `ν = P ∗ μ` and `P ∗ δ_x = P(·|x) ⪯_C δ_x` for all `x`. -/
def AdmitsOrderPreservingCouplings (C : Set (X → ℝ)) : Prop :=
  ∀ μ ν : ProbabilityMeasure X, StochLE C (ν : Measure X) (μ : Measure X) →
    ∃ P : Kernel X X, IsMarkovKernel P ∧ (ν : Measure X) = P ∘ₘ (μ : Measure X) ∧
      ∀ x, StochLE C (P x) (Measure.dirac x)

end StochOptCoupling


