-- Prove2me | Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
-- name    : CarbonPricingTraffic_Model
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:23:01.639718+00:00
-- url     : https://prove2.me/theorems/0e42087c-f93f-512a-b14a-38f8a1aaf611
-- title:
--   Routing model: instances, feasible flows, Wardrop equilibria, budgets (Section 2)
-- statement:
--   An **instance** has a finite set $I$ of commodities, for every $i$ a finite nonempty set $P_i$ of paths and a demand $d_i>0$; $P=\{(i,p)\}$. A flow is $x\in\mathbb R^P$; it is **feasible** ($x\in F$) if $x\ge 0$ and $\sum_{p\in P_i}x_{i,p}=d_i$ for all $i$.
--
--   For a finite set $J$ of externality classes and externality functions $g_{i,p,j}$, the **total externality** is $G_j(x)=\sum_{(i,p)}g_{i,p,j}(x)\,x_{i,p}$, and for prices $\lambda\in\mathbb R^J$ the **perceived cost** is $c^\lambda_{i,p}(x)=\tau_{i,p}(x)+\sum_j\lambda_j g_{i,p,j}(x)$.
--
--   1. **Wardrop equilibrium** (Definition 2.1) for costs $c$: $x\in F$ with $x_{i,p}>0\Rightarrow c_{i,p}(x)\le c_{i,q}(x)$ for all $q\in P_i$. $\mathrm{WE}(\lambda)$ is the set of Wardrop equilibria for $c^\lambda$.
--   2. **Budgets** (Definition 2.2), $B\in\mathbb R^J_{\ge0}$: $x$ (strictly) respects $B$ if $G_j(x)\le B_j$ ($<B_j$) for all $j$; $B$ is (strictly) feasible if some $x\in F$ (strictly) respects it; a flow is implementable if $x\in\mathrm{WE}(\lambda)$ for some $\lambda\ge0$; $B$ is implementable if some implementable flow respects it; $B$ is strictly implementable if for some $\lambda\ge0$ some $x\in\mathrm{WE}(\lambda)$ respects $B$ and every $x\in\mathrm{WE}(\lambda)$ respects $B$.
--   3. **Pareto-minimal** budget (p. 11): feasible, with no feasible $B'\ne B$, $B'\le B$. **Extremal** budget (p. 12): feasible and not $\theta B_1+(1-\theta)B_2$ with $\theta\in(0,1)$ and distinct feasible $B_1,B_2$.
--   4. $u$ **solves LP (1)** (Theorem 3.1): $u\in F$ minimizes $\sum\tau_{i,p}(u)x_{i,p}$ over $x\in F$ with $\sum g_{i,p,j}(u)x_{i,p}\le G_j(u)$ for all $j$.
--   5. A single externality class with constant factors $g_{i,p}$ is `single g0`, with $\mathrm{WE}(\lambda)$ = `WE1` and $G$ = `G1`.
--
--   **Formalization Note** The paths are abstract finite nonempty sets (any network instantiates them). Travel-time and externality functions are total maps on $\mathbb R^P$ of which only the values on $F$ are used; constant externalities are `constExt g0`.
-- source:
--   Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 2, Definitions 2.1 and 2.2, pp. 9–12

import Mathlib

namespace CarbonPricingTraffic

/-!
# The model of Section 2: instances, feasible flows, Wardrop equilibria, budgets

Griesbach, Harks, Klimm, Markl and Warode, *Carbon Pricing in Traffic Networks*,
arXiv:2508.09280v2, Section 2 (p. 9, PDF 9), Definitions 2.1 and 2.2, the parametrized cost
`c^λ`, Pareto-minimal (p. 11) and extremal (p. 12) budget vectors, and the linear program (1)
of Theorem 3.1 (p. 10).

**Formalization Note.**
* An instance (`Inst`) is a finite type `I` of commodities, for every commodity `i` a finite
  nonempty type `P i` of paths, and demands `d i > 0`. The paper's paths are the simple
  `s_i`–`t_i` paths of a directed graph in which `t_i` is reachable from `s_i`; Sections 3–4 only
  use the commodity/path structure, so the abstract finite nonempty path sets are a declared
  generalization (every network instantiates it, see `PANetwork.toInst` for Section 5).
* `P = {(i,p)}` is the sigma type `Path N = Σ i, P i`; a flow is a vector `x : Path N → ℝ`.
* Cost, travel time and externality functions `F → ℝ^P` are total functions
  `Flow N → Flow N`; every notion below only evaluates them at feasible flows, so their values
  off `F` are irrelevant. Continuity is always `ContinuousOn … N.feasible` (continuity on `F`).
* Externality functions are indexed `g j x (i,p)` for a finite type `J` of externality classes;
  a price vector is `price : J → ℝ`. Constant externalities are `constExt g0`.
* Budgets and prices lie in `ℝ^J_{≥0}`: the nonnegativity of a budget vector is part of every
  budget notion of Definition 2.2, the nonnegativity of prices part of implementability.
-/

open scoped BigOperators

/-- An instance of the routing model (Section 2, p. 9): a finite set of commodities `I`, a finite
nonempty set of paths `P i` for every commodity, and demands `d i > 0`. -/
structure Inst where
  /-- commodities -/
  I : Type
  /-- the paths of commodity `i` -/
  P : I → Type
  [instFintypeI : Fintype I]
  [instFintypeP : ∀ i, Fintype (P i)]
  [instNonemptyP : ∀ i, Nonempty (P i)]
  /-- demands -/
  d : I → ℝ
  d_pos : ∀ i, 0 < d i

attribute [instance] Inst.instFintypeI Inst.instFintypeP Inst.instNonemptyP

namespace Inst

variable (N : Inst)

/-- The set `P = {(i,p) : i ∈ I, p ∈ P_i}` of commodity–path pairs. -/
abbrev Path : Type := Σ i, N.P i

/-- A (path) flow: a vector in `ℝ^P`. -/
abbrev Flow : Type := N.Path → ℝ

/-- The set `F` of feasible flows: nonnegative and meeting every demand (p. 9). -/
def feasible : Set N.Flow :=
  {x | (∀ ip, 0 ≤ x ip) ∧ ∀ i, ∑ p : N.P i, x ⟨i, p⟩ = N.d i}

variable {N}
variable {J : Type} [Fintype J]

/-- Constant (flow-independent) externality functions `g_{i,p,j}(x) = g0 j (i,p)`. -/
def constExt (g0 : J → N.Path → ℝ) : J → N.Flow → N.Flow := fun j _ ip => g0 j ip

/-- The total externality `G_j(x) = ∑_{(i,p)} g_{i,p,j}(x) · x_{i,p}` (p. 9). -/
def totalExt (g : J → N.Flow → N.Flow) (j : J) (x : N.Flow) : ℝ :=
  ∑ ip, g j x ip * x ip

/-- The parametrized cost `c^λ_{i,p}(x) = τ_{i,p}(x) + ∑_j λ_j · g_{i,p,j}(x)` (p. 9). -/
def pricedCost (τ : N.Flow → N.Flow) (g : J → N.Flow → N.Flow) (price : J → ℝ) :
    N.Flow → N.Flow :=
  fun x ip => τ x ip + ∑ j, price j * g j x ip

variable (N)

/-- Definition 2.1 (p. 9): a feasible flow `x` is a Wardrop equilibrium for the costs `c` if every
path with positive flow is a cheapest path of its commodity. -/
def IsWardrop (c : N.Flow → N.Flow) (x : N.Flow) : Prop :=
  x ∈ N.feasible ∧ ∀ (i : N.I) (p q : N.P i), 0 < x ⟨i, p⟩ → c x ⟨i, p⟩ ≤ c x ⟨i, q⟩

/-- `WE(λ)`: the Wardrop equilibria with respect to `c^λ` (p. 9). -/
def WE (τ : N.Flow → N.Flow) (g : J → N.Flow → N.Flow) (price : J → ℝ) : Set N.Flow :=
  {x | N.IsWardrop (pricedCost τ g price) x}

/-- `x` respects the budget `B`: `G_j(x) ≤ B_j` for all `j` (Definition 2.2.1). -/
def Respects (g : J → N.Flow → N.Flow) (B : J → ℝ) (x : N.Flow) : Prop :=
  ∀ j, totalExt g j x ≤ B j

/-- `x` strictly respects the budget `B`: `G_j(x) < B_j` for all `j` (Definition 2.2.1). -/
def StrictlyRespects (g : J → N.Flow → N.Flow) (B : J → ℝ) (x : N.Flow) : Prop :=
  ∀ j, totalExt g j x < B j

/-- Definition 2.2.1: a budget vector `B ∈ ℝ^J_{≥0}` is feasible if some feasible flow respects it. -/
def BudgetFeasible (g : J → N.Flow → N.Flow) (B : J → ℝ) : Prop :=
  (∀ j, 0 ≤ B j) ∧ ∃ x ∈ N.feasible, N.Respects g B x

/-- Definition 2.2.1: `B ∈ ℝ^J_{≥0}` is strictly feasible if some feasible flow strictly respects it. -/
def StrictlyFeasible (g : J → N.Flow → N.Flow) (B : J → ℝ) : Prop :=
  (∀ j, 0 ≤ B j) ∧ ∃ x ∈ N.feasible, N.StrictlyRespects g B x

/-- Definition 2.2.2: a flow is implementable if it lies in `WE(λ)` for some `λ ∈ ℝ^J_{≥0}`. -/
def FlowImplementable (τ : N.Flow → N.Flow) (g : J → N.Flow → N.Flow) (x : N.Flow) : Prop :=
  ∃ price : J → ℝ, (∀ j, 0 ≤ price j) ∧ x ∈ N.WE τ g price

/-- Definition 2.2.3: `B ∈ ℝ^J_{≥0}` is implementable if some implementable flow respects it. -/
def BudgetImplementable (τ : N.Flow → N.Flow) (g : J → N.Flow → N.Flow) (B : J → ℝ) : Prop :=
  (∀ j, 0 ≤ B j) ∧ ∃ x, N.FlowImplementable τ g x ∧ N.Respects g B x

/-- Definition 2.2.4: `B ∈ ℝ^J_{≥0}` is strictly implementable if it is implemented via some
`λ ∈ ℝ^J_{≥0}` (some `x ∈ WE(λ)` respects `B`) such that every `x ∈ WE(λ)` respects `B`. -/
def StrictlyImplementable (τ : N.Flow → N.Flow) (g : J → N.Flow → N.Flow) (B : J → ℝ) : Prop :=
  (∀ j, 0 ≤ B j) ∧ ∃ price : J → ℝ, (∀ j, 0 ≤ price j) ∧
    (∃ x ∈ N.WE τ g price, N.Respects g B x) ∧ ∀ x ∈ N.WE τ g price, N.Respects g B x

/-- Pareto-minimal budget vector (p. 11): feasible, and no other feasible `B' ≤ B`. -/
def ParetoMinimal (g : J → N.Flow → N.Flow) (B : J → ℝ) : Prop :=
  N.BudgetFeasible g B ∧ ∀ B' : J → ℝ, N.BudgetFeasible g B' → B' ≤ B → B' = B

/-- Extremal budget vector (p. 12): feasible and not a nontrivial convex combination
`θ B₁ + (1-θ) B₂`, `θ ∈ (0,1)`, of two distinct feasible budget vectors. -/
def Extremal (g : J → N.Flow → N.Flow) (B : J → ℝ) : Prop :=
  N.BudgetFeasible g B ∧ ∀ (B₁ B₂ : J → ℝ) (θ : ℝ), N.BudgetFeasible g B₁ → N.BudgetFeasible g B₂ →
    B₁ ≠ B₂ → 0 < θ → θ < 1 → B ≠ θ • B₁ + (1 - θ) • B₂

/-- `u` solves the linear program (1) of Theorem 3.1 (p. 10): `u` is an optimal solution of
`min_{x ∈ F} ∑ τ_{i,p}(u) x_{i,p}` s.t. `∑ g_{i,p,j}(u) x_{i,p} ≤ G_j(u)` for all `j`
(`u` itself is always feasible for (1)). -/
def SolvesLP1 (τ : N.Flow → N.Flow) (g : J → N.Flow → N.Flow) (u : N.Flow) : Prop :=
  u ∈ N.feasible ∧ ∀ x ∈ N.feasible, (∀ j, ∑ ip, g j u ip * x ip ≤ totalExt g j u) →
    ∑ ip, τ u ip * u ip ≤ ∑ ip, τ u ip * x ip

/-! ### A single externality class (`|J| = 1`) with constant externalities -/

/-- One externality class (`J = Unit`) with constant externality factors `g0 (i,p)`. -/
def single (g0 : N.Path → ℝ) : Unit → N.Flow → N.Flow := fun _ _ ip => g0 ip

/-- `WE(λ)` for a single externality class with constant factors `g0` and scalar price `t`. -/
def WE1 (τ : N.Flow → N.Flow) (g0 : N.Path → ℝ) (t : ℝ) : Set N.Flow :=
  N.WE τ (N.single g0) (fun _ => t)

/-- The total externality `G(x) = ∑ g0(i,p) x_{i,p}` of a single class with constant factors. -/
def G1 (g0 : N.Path → ℝ) (x : N.Flow) : ℝ := ∑ ip, g0 ip * x ip

end Inst

end CarbonPricingTraffic


