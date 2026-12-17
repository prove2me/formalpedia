-- Prove2me | Definitions.hex_87.hex_63.Def_TargetingNoTransfers_Problem1
-- name    : TargetingNoTransfers_Problem1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:35:02.97351+00:00
-- url     : https://prove2.me/theorems/876344ad-a71d-5a7a-af95-db9c391b6023
-- title:
--   The original problem, the renormalization $\Theta=V/\sum_jV_j$ and Problem 1
-- statement:
--   1. **Model** (Section 3): a bounded set $V\subset\mathbb R^N_+$ and a probability law $F$ of values with $F(V^c)=0$, $F(\{0\})=0$ and $F(\{v_i>0\})>0$ for every good $i$.
--   2. **Original problem:** an allocation rule $y:V\to\mathbb R^N_+$ is feasible with supplies $s$ if it satisfies (IC) $v\cdot y(v)\ge v\cdot y(v')$ for all $v,v'\in V$ and (S) $\int y\,dF\le s$ (componentwise, each component integrable); its welfare is (O) $\int v\cdot y(v)\,dF(v)$.
--   3. **Renormalization:** $\Theta=V/\sum_jV_j$, $G=F\circ\Theta^{-1}$; $\lambda$ is a measurable version of $\lambda(\Theta)=E[\sum_jV_j\mid\Theta]$.
--   4. **Problem 1** (for a law $G$ on $\Gamma$, weight $\lambda$ and supplies $s$): $x:\Gamma\to\mathbb R^N_+$ is feasible if (IC') $\theta\cdot x(\theta)\ge\theta\cdot x(\theta')$ for all $\theta,\theta'\in\Gamma$ and (S') $\int_\Gamma x\,dG\le s$; it is optimal if it is feasible and maximizes (O') $\int_\Gamma\lambda(\theta)\,\theta\cdot x(\theta)\,dG(\theta)$ over feasible rules. $W(\lambda,g,s)$ is the supremum of (O') over feasible rules.
--
--   **Formalization Note** Supply constraints are componentwise with integrable components, which excludes the convention $\int=0$ for non-integrable functions and carries the measurability the integrals presuppose. The supremum $W$ is over a nonempty set ($x=0$), bounded above by $\sup\lambda\cdot\sum_is_i$ when $\lambda$ is bounded.
-- source:
--   Tokarski, Targeting Without Transfers, arXiv:2602.00487v7, Section 3 and Section 5 (model, (O), (IC), (S), Θ, G, λ, Problem 1), pp. 5, 10–11

import Mathlib
import Definitions.hex_70.hex_1f.Def_TargetingNoTransfers_Simplex

open MeasureTheory

namespace TargetingNoTransfers

/-!
# The original problem (Section 3) and the renormalized Problem 1 (Section 5)

Tokarski, *Targeting Without Transfers*, arXiv:2602.00487v7: the model (Section 3, p. 5,
objective (O), constraints (IC), (S)), the renormalization `Θ = V/∑_j V_j`, `G` and
`λ(Θ) = E[∑_j V_j ∣ Θ]` (Section 5, p. 10) and Problem 1 ((O'), (IC'), (S'), p. 11).

**Formalization Note.**
* The value distribution `F` is a measure on `ℝ^N`; "support on a bounded set `V ⊂ ℝ^N_+`" is
  `F Vᶜ = 0` with `V` bounded and inside the orthant (`IsValueModel`). An allocation rule is a
  function on all of `ℝ^N`; only its values on `V` (resp. `Γ`) are constrained.
* Supplies `s` are a point of `ℝ^N`; `∫ y dF ≤ s` is read componentwise, with each component of
  `y` `F`-integrable. For nonnegative `y` this is the same as a finite Lebesgue integral bounded
  by `s_i`; it rules out the Bochner convention `∫ = 0` for non-integrable functions.
  Integrability also carries the (almost-everywhere) measurability that the paper's integrals
  presuppose; no other measurability is imposed on allocation rules.
* `normalize v = v / ∑ v_i` is the paper's `v ↦ v/∑_j v_j`; `G = F.map normalize` (the paper
  excludes `V = 0`, footnote 4: `F {0} = 0`).
* `IsWeightOf F lam`: `lam` is a measurable version of `λ`, `λ(Θ) = E[∑_j V_j ∣ Θ]`, i.e.
  `lam ∘ normalize` is `F`-a.e. the conditional expectation of `∑_j V_j` given `σ(Θ)`.
* Problem 1 is stated for an arbitrary measure `G` on `ℝ^N` (in the paper `G` has a density on
  `Γ`); (IC') is required for every pair `θ, θ' ∈ Γ`, pointwise.
* `value1 G lam s` (the paper's `W(λ, g, s)`, p. 26) is the supremum of (O') over feasible
  rules. The feasible set contains `x = 0` and (O') is bounded above by `sup λ · ∑ s_i` when
  `λ` is bounded, so this real supremum is the paper's.
-/

/-- Section 3 model (p. 5): `V ⊂ ℝ^N_+` bounded, `F` a probability law concentrated on `V`, no
mass at `0`, and positive mass on `{v_i > 0}` for every good `i`. -/
def IsValueModel {N : ℕ} (V : Set (Pt N)) (F : Measure (Pt N)) : Prop :=
  IsProbabilityMeasure F ∧ V ⊆ {v | ∀ i, 0 ≤ v i} ∧ Bornology.IsBounded V ∧ F Vᶜ = 0 ∧
    F {0} = 0 ∧ ∀ i, 0 < F {v | 0 < v i}

/-- The supply constraint `∫ y dμ ≤ s`, componentwise, with integrable components. -/
def SupplyOK {N : ℕ} (μ : Measure (Pt N)) (s : Pt N) (y : Pt N → Pt N) : Prop :=
  ∀ i, Integrable (fun v => y v i) μ ∧ ∫ v, y v i ∂μ ≤ s i

/-- Feasibility in the original problem with supplies `s`: `y(v) ∈ ℝ^N_+` on `V`, (IC) for all
`v, v' ∈ V`, and (S). -/
def FeasibleOrig {N : ℕ} (V : Set (Pt N)) (F : Measure (Pt N)) (s : Pt N) (y : Pt N → Pt N) :
    Prop :=
  (∀ v ∈ V, ∀ i, 0 ≤ y v i) ∧ (∀ v ∈ V, ∀ v' ∈ V, dot v (y v') ≤ dot v (y v)) ∧ SupplyOK F s y

/-- Utilitarian welfare (O): `∫ v · y(v) dF(v)`. -/
noncomputable def welfareOrig {N : ℕ} (F : Measure (Pt N)) (y : Pt N → Pt N) : ℝ :=
  ∫ v, dot v (y v) ∂F

/-- The renormalization `v ↦ v / ∑_j v_j`. -/
noncomputable def normalize {N : ℕ} (v : Pt N) : Pt N := (∑ i, v i)⁻¹ • v

/-- `lam` is (a measurable version of) `λ`, with `λ(Θ) = E[∑_j V_j ∣ Θ]` (p. 10). -/
def IsWeightOf {N : ℕ} (F : Measure (Pt N)) (lam : Pt N → ℝ) : Prop :=
  Measurable lam ∧
    (fun v => lam (normalize v)) =ᵐ[F]
      F[fun v => ∑ i, v i | MeasurableSpace.comap normalize inferInstance]

/-- An allocation rule on `Γ`: `x(θ) ∈ ℝ^N_+` for every `θ ∈ Γ`. -/
def IsAllocation {N : ℕ} (x : Pt N → Pt N) : Prop := ∀ θ ∈ simplex N, ∀ i, 0 ≤ x θ i

/-- (IC'): `θ · x(θ) ≥ θ · x(θ')` for all `θ, θ' ∈ Γ`. -/
def IsIC {N : ℕ} (x : Pt N → Pt N) : Prop :=
  ∀ θ ∈ simplex N, ∀ θ' ∈ simplex N, dot θ (x θ') ≤ dot θ (x θ)

/-- Feasibility in Problem 1: allocation rule, (IC') and (S'). -/
def IsFeasible1 {N : ℕ} (G : Measure (Pt N)) (s : Pt N) (x : Pt N → Pt N) : Prop :=
  IsAllocation x ∧ IsIC x ∧ SupplyOK G s x

/-- The objective (O'): `∫_Γ λ(θ) θ · x(θ) dG(θ)`. -/
noncomputable def objective1 {N : ℕ} (G : Measure (Pt N)) (lam : Pt N → ℝ) (x : Pt N → Pt N) :
    ℝ :=
  ∫ θ, lam θ * dot θ (x θ) ∂G

/-- `x` solves Problem 1: it is feasible and attains the supremum of (O') over feasible rules. -/
def IsOptimal1 {N : ℕ} (G : Measure (Pt N)) (lam : Pt N → ℝ) (s : Pt N) (x : Pt N → Pt N) :
    Prop :=
  IsFeasible1 G s x ∧ ∀ x', IsFeasible1 G s x' → objective1 G lam x' ≤ objective1 G lam x

/-- The value `W` of Problem 1 (p. 26). -/
noncomputable def value1 {N : ℕ} (G : Measure (Pt N)) (lam : Pt N → ℝ) (s : Pt N) : ℝ :=
  sSup (objective1 G lam '' {x | IsFeasible1 G s x})

end TargetingNoTransfers


