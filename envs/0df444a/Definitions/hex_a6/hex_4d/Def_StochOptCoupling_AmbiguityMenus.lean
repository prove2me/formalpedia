-- Prove2me | Definitions.hex_a6.hex_4d.Def_StochOptCoupling_AmbiguityMenus
-- name    : StochOptCoupling_AmbiguityMenus
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:35.223003+00:00
-- url     : https://prove2.me/theorems/a64d5caa-ab28-5eef-853d-408f28b8e894
-- title:
--   Section 5.2: Hurwicz representations of stochastic-orbit menus, expected utility representations and preferences, strongly non-min-closed cones
-- statement:
--   Let $C$ be a test cone on the outcome space $X$.
--
--   - The **Hurwicz value** of a menu $A\subseteq\Delta(X)$ is $V(A)=\alpha\sup_{\mu\in A}\int u\,d\mu+(1-\alpha)\inf_{\mu\in A}\int u\,d\mu$.
--   - For the stochastic-orbit menu $A_C(\mu)=\{\nu:\nu\preceq_C\mu\}$, the induced representation is $\tilde V(\mu)=V(A_C(\mu))$. It induces the preference $\mu_1\tilde\precsim\mu_2\iff\tilde V(\mu_1)\le\tilde V(\mu_2)$.
--   - $\tilde V$ is an **expected utility representation** if $\tilde V(\mu)=\int\hat u\,d\mu$ for some bounded Borel $\hat u$.
--   - The preference is an **expected utility preference** if, for some bounded Borel $\hat u$, $\tilde V(\mu_1)\le\tilde V(\mu_2)\iff\int\hat u\,d\mu_1\le\int\hat u\,d\mu_2$ for all $\mu_1,\mu_2$.
--   - $g$ **solves (Dual)** for $f$ and $\mu$ if $g\in C$, $g\ge f$, and $\int g\,d\mu\le\int g'\,d\mu$ for every $g'\in C$ with $g'\ge f$.
--   - $g_1$ is **affinely related** to $g_2$ under $\mu$ if $g_1=ag_2+b$ $\mu$-a.e. for some $a,b\in\mathbb R$.
--   - For a compact $X=K\subseteq\mathbb R^n$, $C$ is **strongly non-min-closed** if the following objects exist: a continuous $f$; a lottery $\mu_0=\rho\cdot\text{Lebesgue}$ with density $\rho\ge c>0$ on $K$; and two distinct continuous solutions $g_1,g_2$ of (Dual) for $f$ and $\mu_0$ such that neither is affinely related to the other under $\mu_0$.
-- source:
--   Frank Yang and Kai Hao Yang, Stochastic Optimization and Coupling, arXiv:2603.11448v1, Section 5.2, Objective Ambiguity Aversion, p. 44 (PDF 44)

import Mathlib
import Definitions.hex_a4.hex_b8.Def_StochOptCoupling_Primitives
import Definitions.hex_eb.hex_bc.Def_StochOptCoupling_TestCone

open MeasureTheory

namespace StochOptCoupling

section General

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- Olszewski's Hurwicz representation of a menu `A ⊆ Δ(X)` (Section 5.2, p. 44):
`V(A) = α max_{μ ∈ A} ∫ u dμ + (1 - α) min_{μ ∈ A} ∫ u dμ` (supremum and infimum of the values). -/
noncomputable def hurwiczValue (u : X → ℝ) (α : ℝ) (A : Set (ProbabilityMeasure X)) : ℝ :=
  α * sSup ((fun μ : ProbabilityMeasure X => ∫ x, u x ∂(μ : Measure X)) '' A) +
    (1 - α) * sInf ((fun μ : ProbabilityMeasure X => ∫ x, u x ∂(μ : Measure X)) '' A)

/-- The induced representation over lotteries (p. 45): `Ṽ(μ) = V(A_C(μ))` with the stochastic-orbit
menu `A_C(μ) = {ν : ν ⪯_C μ}`. -/
noncomputable def orbitMenuValue (C : Set (X → ℝ)) (u : X → ℝ) (α : ℝ)
    (μ : ProbabilityMeasure X) : ℝ :=
  hurwiczValue u α (orbit C μ)

/-- `V` is an expected utility representation (p. 45): `V(μ) = ∫ û dμ` for some bounded Borel
`û : X → ℝ`. -/
def IsEURepresentation (V : ProbabilityMeasure X → ℝ) : Prop :=
  ∃ û : X → ℝ, Measurable û ∧ (∃ B : ℝ, ∀ x, |û x| ≤ B) ∧
    ∀ μ : ProbabilityMeasure X, V μ = ∫ x, û x ∂(μ : Measure X)

/-- The preference `μ₁ ≾̃ μ₂ ⇔ V(μ₁) ≤ V(μ₂)` is an expected utility preference (p. 45): there is a
bounded Borel `û : X → ℝ` with `μ₁ ≾̃ μ₂ ⇔ ∫ û dμ₁ ≤ ∫ û dμ₂`. -/
def IsEUPreference (V : ProbabilityMeasure X → ℝ) : Prop :=
  ∃ û : X → ℝ, Measurable û ∧ (∃ B : ℝ, ∀ x, |û x| ≤ B) ∧ ∀ μ₁ μ₂ : ProbabilityMeasure X,
    (V μ₁ ≤ V μ₂ ↔ ∫ x, û x ∂(μ₁ : Measure X) ≤ ∫ x, û x ∂(μ₂ : Measure X))

/-- `g` solves the problem (Dual) `min_{g ∈ C, g ≥ f} ∫ g dμ` (p. 45). -/
def IsDualSolution (C : Set (X → ℝ)) (f : X → ℝ) (μ : ProbabilityMeasure X) (g : X → ℝ) : Prop :=
  g ∈ C ∧ f ≤ g ∧ ∀ g' ∈ C, f ≤ g' → ∫ x, g x ∂(μ : Measure X) ≤ ∫ x, g' x ∂(μ : Measure X)

/-- `g₁` is an affine transform of `g₂`, `μ`-a.e.: `g₁ = a g₂ + b` `μ`-a.e. for some `a, b ∈ ℝ`. -/
def AffinelyRelated (μ : ProbabilityMeasure X) (g₁ g₂ : X → ℝ) : Prop :=
  ∃ a b : ℝ, g₁ =ᵐ[(μ : Measure X)] fun x => a * g₂ x + b

end General

/-- `C` is strongly non-min-closed (pp. 45-46), for outcomes in a compact `K ⊆ ℝⁿ`: there are a
continuous `f` and a lottery `μ₀`, absolutely continuous with respect to Lebesgue measure with a density
bounded away from zero, such that (Dual) has two distinct continuous solutions `g₁, g₂` that are not
affinely related (neither is `μ₀`-a.e. an affine transform of the other). -/
def StronglyNonMinClosed {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (C : Set (K → ℝ)) : Prop :=
  ∃ f : C(K, ℝ), ∃ μ₀ : ProbabilityMeasure K,
    (∃ ρ : K → ENNReal, Measurable ρ ∧ ∃ c : ℝ, 0 < c ∧ (∀ x, ENNReal.ofReal c ≤ ρ x) ∧
      (μ₀ : Measure K) = (lebOn K).withDensity ρ) ∧
    ∃ g₁ g₂ : K → ℝ, Continuous g₁ ∧ Continuous g₂ ∧ IsDualSolution C f μ₀ g₁ ∧
      IsDualSolution C f μ₀ g₂ ∧ g₁ ≠ g₂ ∧ ¬ AffinelyRelated μ₀ g₁ g₂ ∧ ¬ AffinelyRelated μ₀ g₂ g₁

end StochOptCoupling


