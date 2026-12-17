-- Prove2me | Definitions.hex_97.hex_d1.Def_LaborFisherCE_Market
-- name    : LaborFisherCE_Market
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:38:10.075209+00:00
-- url     : https://prove2.me/theorems/97d17c84-b7f6-54a7-9f30-f0a1ac4215a1
-- title:
--   The labor market, demand and supply sets, competitive equilibrium (Definitions 1–2, Assumption 1)
-- statement:
--   A **labor market** has $n$ users, $m$ workers and $k$ divisible tasks. User $i$ has a budget $B_i$ and a utility function $u_i$ on bundles $z\in\mathbb R^k$; worker $j$ has an earning requirement $E_j$ and a disutility function $d_j$. In the **linear** market $u_i(z)=\sum_\ell v_{i\ell}z_\ell$ and $d_j(z)=\sum_\ell c_{j\ell}z_\ell$ with $v\in\mathbb R^{n\times k}_+$, $c\in\mathbb R^{m\times k}_+$ (Definition 1).
--
--   At prices $p$ the **demand** $D^*_i(p)$ is the set of bundles $z\in\mathbb R^k_+$ with $\sum_\ell p_\ell z_\ell\le B_i$ that maximize $u_i$ among all such bundles; the **supply** $S^*_j(p)$ is the set of bundles $z\in\mathbb R^k_+$ with $\sum_\ell p_\ell z_\ell\ge E_j$ that minimize $d_j$ among all such bundles.
--
--   **Definition 2.** $(p,x,y)$ is a **competitive equilibrium** if $p\in\mathbb R^k_+$, $x_i\in D^*_i(p)$ for every user, $y_j\in S^*_j(p)$ for every worker, and $\sum_i x_{i\ell}=\sum_j y_{j\ell}$ for every task. A **CE price** is a $p$ that some $(x,y)$ completes to a competitive equilibrium. The predicate is stated for arbitrary endowments.
--
--   **Standing assumptions** (pp. 8–9): $n,m,k\ge1$, $B_i>0$, $E_j>0$, $\sum_iB_i=\sum_jE_j$ (and, for the linear market, $v,c\ge0$). **Assumption 1** (p. 9): every task has a user with $v_{i\ell}>0$, every $c_{j\ell}>0$, every user has a task with $v_{i\ell}>0$. **Section 4** (p. 11): all $B_i$, $E_j$ are integers.
--
--   **Formalization Note** Indices are `Fin n`, `Fin m`, `Fin k`. Definition 1 prints the price space as $\mathbb R^n_+$; prices are indexed by the $k$ tasks, so $p\in\mathbb R^k_+$ (as on p. 9, line 3). The standing assumptions are separate predicates (`Market.Standing`, `LinearMarket.Standing`, `Assumption1`, `IntegralEndowments`) so that Theorem 7 can use the CE predicate with redistributed endowments that may be $0$.
-- source:
--   Chaudhury, Kroer, Mehta, Nan and Yang, Competitive Equilibrium in Labor Economies through the Lens of Goods and Chores Fisher Markets, arXiv:2606.15060v1, pp. 8–9, Section 2, Definitions 1–2, Assumption 1; p. 11 (integral endowments)

import Mathlib

/-!
# The labor market and its competitive equilibria

Chaudhury, Kroer, Mehta, Nan and Yang, *Competitive Equilibrium in Labor Economies through the
Lens of Goods and Chores Fisher Markets*, arXiv:2606.15060v1, Section 2 (pp. 8–9),
Definitions 1–2 and Assumption 1 (p. 9), Section 4 standing assumption (p. 11).

* `n` users, `m` workers, `k` divisible tasks, indexed by `Fin n`, `Fin m`, `Fin k`.
* A bundle is a vector `z : Fin k → ℝ`; bundles are required to lie in the orthant `ℝ^k_+`.
* User `i` has budget `B i` and utility `u i`; worker `j` has earning requirement `E j` and
  disutility `d j`. `Market` carries general (dis)utility functions (Appendix A),
  `LinearMarket` the linear ones `u_i(x_i) = Σ_ℓ v_iℓ x_iℓ`, `d_j(y_j) = Σ_ℓ c_jℓ y_jℓ` (p. 8).
* `IsCE u d B E p x y` is Definition 2 (p. 9): `p ∈ ℝ^k_+` (Definition 1 prints `ℝ^n_+`, a typo
  for the price space of the `k` tasks), every `x i` is in user `i`'s demand set, every `y j` in
  worker `j`'s supply set, and the market clears task by task. It is stated for arbitrary
  endowments (Theorem 7 uses redistributed endowments that may vanish); the positivity of `B`,
  `E` and `Σ B = Σ E` are the separate standing assumption `Market.Standing` (pp. 8–9).
-/

namespace LaborFisherCE

open Finset

/-- The nonnegative orthant `ℝ^k_+`, the consumption set of every agent. -/
def orthant (k : ℕ) : Set (Fin k → ℝ) := {z | ∀ ℓ, 0 ≤ z ℓ}

/-- The cost `Σ_ℓ p_ℓ z_ℓ` of a bundle `z` at prices `p`. -/
def cost {k : ℕ} (p z : Fin k → ℝ) : ℝ := ∑ ℓ, p ℓ * z ℓ

/-- A user's budget set: bundles `z ≥ 0` with `Σ_ℓ p_ℓ z_ℓ ≤ B`. -/
def budgetSet {k : ℕ} (p : Fin k → ℝ) (B : ℝ) : Set (Fin k → ℝ) :=
  {z | z ∈ orthant k ∧ cost p z ≤ B}

/-- A worker's earning set: bundles `z ≥ 0` with `Σ_ℓ p_ℓ z_ℓ ≥ E`. -/
def earningSet {k : ℕ} (p : Fin k → ℝ) (E : ℝ) : Set (Fin k → ℝ) :=
  {z | z ∈ orthant k ∧ E ≤ cost p z}

/-- The demand `D*_i(p)`: the utility-maximizing bundles of the budget set (Definition 2). -/
def demandSet {k : ℕ} (u : (Fin k → ℝ) → ℝ) (p : Fin k → ℝ) (B : ℝ) : Set (Fin k → ℝ) :=
  {z | z ∈ budgetSet p B ∧ ∀ z' ∈ budgetSet p B, u z' ≤ u z}

/-- The supply `S*_j(p)`: the disutility-minimizing bundles of the earning set (Definition 2). -/
def supplySet {k : ℕ} (d : (Fin k → ℝ) → ℝ) (p : Fin k → ℝ) (E : ℝ) : Set (Fin k → ℝ) :=
  {z | z ∈ earningSet p E ∧ ∀ z' ∈ earningSet p E, d z ≤ d z'}

/-- **Definition 2 (Competitive Equilibrium)**, p. 9, for arbitrary (dis)utility functions and
endowments: prices `p ∈ ℝ^k_+`, user optimality, worker optimality and market clearing
`Σ_i x_iℓ = Σ_j y_jℓ` for every task `ℓ`. -/
def IsCE {n m k : ℕ} (u : Fin n → (Fin k → ℝ) → ℝ) (d : Fin m → (Fin k → ℝ) → ℝ)
    (B : Fin n → ℝ) (E : Fin m → ℝ) (p : Fin k → ℝ) (x : Fin n → Fin k → ℝ)
    (y : Fin m → Fin k → ℝ) : Prop :=
  (∀ ℓ, 0 ≤ p ℓ) ∧ (∀ i, x i ∈ demandSet (u i) p (B i)) ∧
    (∀ j, y j ∈ supplySet (d j) p (E j)) ∧ ∀ ℓ, ∑ i, x i ℓ = ∑ j, y j ℓ

/-- A labor market with general utility functions `u i` and disutility functions `d j` on
bundles, budgets `B i` and earning requirements `E j` (Section 2; Appendix A). -/
structure Market (n m k : ℕ) where
  /-- utility of user `i` -/
  u : Fin n → (Fin k → ℝ) → ℝ
  /-- disutility of worker `j` -/
  d : Fin m → (Fin k → ℝ) → ℝ
  /-- budget of user `i` -/
  B : Fin n → ℝ
  /-- earning requirement of worker `j` -/
  E : Fin m → ℝ

/-- The standing assumptions of the model (Section 2, pp. 8–9): at least one user, worker and
task, every budget `B_i > 0`, every earning requirement `E_j > 0`, and `Σ_i B_i = Σ_j E_j`. -/
def Market.Standing {n m k : ℕ} (M : Market n m k) : Prop :=
  0 < n ∧ 0 < m ∧ 0 < k ∧ (∀ i, 0 < M.B i) ∧ (∀ j, 0 < M.E j) ∧ ∑ i, M.B i = ∑ j, M.E j

/-- `(p, x, y)` is a competitive equilibrium of the market `M` (Definition 2). -/
def Market.IsCE {n m k : ℕ} (M : Market n m k) (p : Fin k → ℝ) (x : Fin n → Fin k → ℝ)
    (y : Fin m → Fin k → ℝ) : Prop :=
  LaborFisherCE.IsCE M.u M.d M.B M.E p x y

/-- `p` is a competitive equilibrium price vector: some allocations `(x, y)` complete it to a
competitive equilibrium. -/
def Market.IsCEPrice {n m k : ℕ} (M : Market n m k) (p : Fin k → ℝ) : Prop :=
  ∃ x y, M.IsCE p x y

/-- A linear labor market (Definition 1, p. 9): unit utilities `v i ℓ`, unit disutilities
`c j ℓ`, budgets `B i`, earning requirements `E j`. -/
structure LinearMarket (n m k : ℕ) where
  /-- unit utility of task `ℓ` for user `i` -/
  v : Fin n → Fin k → ℝ
  /-- unit disutility of task `ℓ` for worker `j` -/
  c : Fin m → Fin k → ℝ
  /-- budget of user `i` -/
  B : Fin n → ℝ
  /-- earning requirement of worker `j` -/
  E : Fin m → ℝ

/-- The linear function `z ↦ Σ_ℓ a_ℓ z_ℓ`. -/
def linFun {k : ℕ} (a : Fin k → ℝ) (z : Fin k → ℝ) : ℝ := ∑ ℓ, a ℓ * z ℓ

/-- The market with linear utilities `u_i(x_i) = Σ_ℓ v_iℓ x_iℓ` and disutilities
`d_j(y_j) = Σ_ℓ c_jℓ y_jℓ` (p. 8). -/
def LinearMarket.toMarket {n m k : ℕ} (M : LinearMarket n m k) : Market n m k where
  u i := linFun (M.v i)
  d j := linFun (M.c j)
  B := M.B
  E := M.E

/-- Standing assumptions of the linear market (pp. 8–9): those of `Market.Standing`, and
`v ∈ ℝ^{n×k}_+`, `c ∈ ℝ^{m×k}_+` (Definition 1). -/
def LinearMarket.Standing {n m k : ℕ} (M : LinearMarket n m k) : Prop :=
  M.toMarket.Standing ∧ (∀ i ℓ, 0 ≤ M.v i ℓ) ∧ (∀ j ℓ, 0 ≤ M.c j ℓ)

/-- **Assumption 1**, p. 9: every task is valued by some user, every unit disutility is
positive, and every user values some task. -/
def LinearMarket.Assumption1 {n m k : ℕ} (M : LinearMarket n m k) : Prop :=
  (∀ ℓ, ∃ i, 0 < M.v i ℓ) ∧ (∀ j ℓ, 0 < M.c j ℓ) ∧ (∀ i, ∃ ℓ, 0 < M.v i ℓ)

/-- Section 4's standing assumption (p. 11): all budgets and earning requirements are
integers. -/
def LinearMarket.IntegralEndowments {n m k : ℕ} (M : LinearMarket n m k) : Prop :=
  (∀ i, ∃ z : ℤ, M.B i = z) ∧ (∀ j, ∃ z : ℤ, M.E j = z)

/-- `(p, x, y)` is a competitive equilibrium of the linear market. -/
def LinearMarket.IsCE {n m k : ℕ} (M : LinearMarket n m k) (p : Fin k → ℝ)
    (x : Fin n → Fin k → ℝ) (y : Fin m → Fin k → ℝ) : Prop :=
  M.toMarket.IsCE p x y

/-- `p` is a competitive equilibrium price vector of the linear market. -/
def LinearMarket.IsCEPrice {n m k : ℕ} (M : LinearMarket n m k) (p : Fin k → ℝ) : Prop :=
  M.toMarket.IsCEPrice p

end LaborFisherCE


