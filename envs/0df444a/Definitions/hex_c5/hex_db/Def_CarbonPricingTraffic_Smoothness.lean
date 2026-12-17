-- Prove2me | Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness
-- name    : CarbonPricingTraffic_Smoothness
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:24:08.808573+00:00
-- url     : https://prove2.me/theorems/c5db5639-f775-521e-9eff-4ffaaf08b37e
-- title:
--   Smoothness, R(C), the implementability factor σ(C) and the price of stability
-- statement:
--   1. **$(\alpha,\beta)$-smoothness** (Definition 3.1): for $\alpha>0$, $\beta\in[0,1)$, a map $c:F\to\mathbb R^P_{\ge0}$ is $(\alpha,\beta)$-smooth if $\langle c(x),y\rangle\le\alpha\langle c(y),y\rangle+\beta\langle c(x),x\rangle$ for all $x,y\in F$.
--   2. A **class** $C$ of functions $c:F\to\mathbb R^P_{\ge0}$ is a predicate on (instance, function); it is a class of continuous functions if every member is continuous on $F$ with values in $\mathbb R^P_{\ge0}$.
--   3. $R(C)=\sup_{c\in C}\inf\{\alpha/(1-\beta) : c \text{ is } (\alpha,\beta)\text{-smooth}\}$ in $[0,\infty]$ ($\inf\emptyset=\infty$).
--   4. The **implementability factor** $\sigma(C)$ (p. 16): the infimum of all $\alpha\ge0$ such that in every instance with travel times continuous on $F$ and every externality function from $C$, $\alpha B$ is implementable for every strictly feasible $B$ ($\infty$ if none).
--   5. The **price of stability** $\mathrm{PoS}(C)$: the supremum over instances with travel time function $\tau\in C$ of $\min_{x\in\mathrm{WE}}\langle\tau(x),x\rangle/\min_{x\in F}\langle\tau(x),x\rangle$, with $0/0=0$ and $r/0=\infty$.
--   6. $D=\max_{x\in F}\langle\tau(x),y-x\rangle$ (Theorem 3.4) is `maxGap`.
--
--   **Formalization Note** All three quantities are computed in $\mathbb R_{\ge0}\cup\{\infty\}$ (`ℝ≥0∞`), whose division has $0/0=0$ and $r/0=\infty$ for $r>0$. Minima over $F$ and over the equilibria are infima, attained for continuous $\tau$. `maxGap` is a real `sSup`, the maximum for $\tau$ continuous on the compact $F$.
-- source:
--   Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Definition 3.1 and pp. 14–16

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-!
# Smoothness, the bound `R(C)`, the implementability factor `σ(C)` and the price of stability

Griesbach, Harks, Klimm, Markl and Warode, *Carbon Pricing in Traffic Networks*,
arXiv:2508.09280v2: Definition 3.1 and `R(C)` (p. 14, PDF 14), the constant `D` of Theorem 3.4
(p. 15), the implementability factor `σ(C)` and the price of stability (p. 16, PDF 16).

**Formalization Note.**
* `IsSmooth N c α β` is Definition 3.1: `α > 0`, `β ∈ [0,1)`, `c` maps `F` into `ℝ^P_{≥0}`, and
  `⟨c(x), y⟩ ≤ α⟨c(y), y⟩ + β⟨c(x), x⟩` for all `x, y ∈ F`.
* A class `C` of functions `c : F → ℝ^P_{≥0}` depends on the instance (its domain `F` does), so it
  is a predicate `FunctionClass` on pairs (instance, function). `IsContinuousClass C` says every
  member is continuous on `F` with values in `ℝ^P_{≥0}` ("a class of continuous functions
  `c : F → ℝ^P_{≥0}`").
* `R(C)`, `σ(C)` and `PoS(C)` take values in `[0, ∞]` and are computed in `ℝ≥0∞`: the infimum of
  the empty set is `∞` (`inf ∅ = ∞`, p. 14), the supremum over an empty class is `0`.
* `σ(C)` (p. 16) is the infimum of the `α ≥ 0` such that, in every instance (any finite set `J` of
  externality classes) with travel times continuous on `F` and every externality function
  `g_j` drawn from `C`, `α · B` is implementable for every strictly feasible `B`.
* `PoS(C)` (p. 16) is the supremum over instances with travel time function `τ ∈ C` of the ratio
  `min_{x ∈ WE} ⟨τ(x), x⟩ / min_{x ∈ F} ⟨τ(x), x⟩` (`WE` the Wardrop equilibria of `τ`). In
  `ℝ≥0∞`, `0/0 = 0` (the paper's convention, p. 14) and `r/0 = ∞` for `r > 0`. Both minima are
  infima in `ℝ≥0∞` of `ofReal` of nonnegative totals; they are attained for continuous `τ`
  (compact `F`; `WE` nonempty and closed).
* `maxGap N τ y = max_{x ∈ F} ⟨τ(x), y − x⟩` is `D` of Theorem 3.4 (p. 15), taken as `sSup` of the
  image of `F`; for `τ` continuous on the compact nonempty `F` the image is compact and nonempty,
  so the supremum is the maximum.
-/

open scoped BigOperators ENNReal

/-- Definition 3.1 (p. 14): `c : F → ℝ^P_{≥0}` is `(α, β)`-smooth. -/
def IsSmooth (N : Inst) (c : N.Flow → N.Flow) (α β : ℝ) : Prop :=
  0 < α ∧ 0 ≤ β ∧ β < 1 ∧ (∀ x ∈ N.feasible, ∀ ip, 0 ≤ c x ip) ∧
    ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      ∑ ip, c x ip * y ip ≤ α * ∑ ip, c y ip * y ip + β * ∑ ip, c x ip * x ip

/-- A class of cost functions, one subset for every instance (the domain `F` depends on it). -/
def FunctionClass : Type 1 := ∀ N : Inst, (N.Flow → N.Flow) → Prop

/-- A class of continuous functions `c : F → ℝ^P_{≥0}`. -/
def IsContinuousClass (C : FunctionClass) : Prop :=
  ∀ (N : Inst) (c : N.Flow → N.Flow), C N c →
    ContinuousOn c N.feasible ∧ ∀ x ∈ N.feasible, ∀ ip, 0 ≤ c x ip

/-- `R(C) = sup_{c ∈ C} inf {α/(1-β) : c is (α,β)-smooth}` (p. 14), in `[0, ∞]`. -/
noncomputable def smoothnessBound (C : FunctionClass) : ℝ≥0∞ :=
  ⨆ (N : Inst) (c : N.Flow → N.Flow) (_ : C N c),
    ⨅ (α : ℝ) (β : ℝ) (_ : IsSmooth N c α β), ENNReal.ofReal (α / (1 - β))

/-- The property defining `σ(C)` (p. 16): in every instance with travel times continuous on `F`
and externality functions drawn from `C`, scaling any strictly feasible budget by `α` makes it
implementable. -/
def ScalingImplements (C : FunctionClass) (α : ℝ) : Prop :=
  ∀ (N : Inst) (J : Type) [Fintype J] (τ : N.Flow → N.Flow) (g : J → N.Flow → N.Flow),
    ContinuousOn τ N.feasible → (∀ j, C N (g j)) →
      ∀ B : J → ℝ, N.StrictlyFeasible g B → N.BudgetImplementable τ g (α • B)

/-- The implementability factor `σ(C)` (p. 16): the infimum of all `α ≥ 0` with
`ScalingImplements C α`, in `[0, ∞]` (`∞` if there is none). -/
noncomputable def implementabilityFactor (C : FunctionClass) : ℝ≥0∞ :=
  ⨅ (α : ℝ) (_ : 0 ≤ α) (_ : ScalingImplements C α), ENNReal.ofReal α

/-- The total travel time `⟨τ(x), x⟩`. -/
def totalTravel {N : Inst} (τ : N.Flow → N.Flow) (x : N.Flow) : ℝ := ∑ ip, τ x ip * x ip

/-- The price of stability of `C` (p. 16): the supremum over instances with travel time function
`τ ∈ C` of (least total travel time of a Wardrop equilibrium of `τ`) / (least total travel time
of a feasible flow), with `0/0 = 0` and `r/0 = ∞` (`ℝ≥0∞` division). -/
noncomputable def priceOfStability (C : FunctionClass) : ℝ≥0∞ :=
  ⨆ (N : Inst) (τ : N.Flow → N.Flow) (_ : C N τ),
    (⨅ (x : N.Flow) (_ : N.IsWardrop τ x), ENNReal.ofReal (totalTravel τ x)) /
      (⨅ (x : N.Flow) (_ : x ∈ N.feasible), ENNReal.ofReal (totalTravel τ x))

/-- `D = max_{x ∈ F} ⟨τ(x), y − x⟩` of Theorem 3.4 (p. 15). -/
noncomputable def maxGap (N : Inst) (τ : N.Flow → N.Flow) (y : N.Flow) : ℝ :=
  sSup ((fun x => ∑ ip, τ x ip * (y ip - x ip)) '' N.feasible)

end CarbonPricingTraffic


