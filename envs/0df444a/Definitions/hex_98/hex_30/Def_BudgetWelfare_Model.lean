-- Prove2me | Definitions.hex_98.hex_30.Def_BudgetWelfare_Model
-- name    : BudgetWelfare_Model
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:15:13.407289+00:00
-- url     : https://prove2.me/theorems/983093b5-ef86-598b-86d9-7e4b31e4b87c
-- title:
--   Profiles $\mathcal P_{n,m}$, order statistics $\mu^k$ and budget-aggregation mechanisms
-- statement:
--   $n$ voters distribute a normalized budget of $1$ over $m \ge 2$ alternatives. Voter $i$ reports $p_i \in \Delta(m-1) = \{v \in [0,1]^m \mid \sum_j v_j = 1\}$, and the profile is $P = (p_1,\dots,p_n) \in \mathcal P_{n,m} = \Delta(m-1)^n$. For $k \in [n]$, $\mu^k_j$ is the $k$-th smallest element of $\{p_{i,j} \mid i \in [n]\}$ (with multiplicity), and $\mu^0_j = 0$. A **budget-aggregation mechanism** is a family of maps $A_{n,m} : \mathcal P_{n,m} \to \Delta(m-1)$, one for each $n \ge 1$ and $m \ge 2$.
--
--   **Formalization Note** Voters are `Fin n`, alternatives `Fin m` (0-based). A `Mechanism` assigns a vector of $\mathbb R^m$ to every profile; `IsMechanism A` states that the values lie in $\Delta(m-1)$ for $n \ge 1$, $m \ge 2$. $\mu^k_j$ is entry $k-1$ of the sorted list of the $n$ votes on $j$.
-- source:
--   Cembrano, Freeman, Schmidt-Kraepelin, Utke, Social Welfare in Budget Aggregation, arXiv:2602.23027v2, §2, p. 4 (PDF p. 5)

import Mathlib

namespace BudgetWelfare

/-- A **profile** `P = (p_1, …, p_n) ∈ 𝒫_{n,m} = (Δ(m−1))^n` (Cembrano, Freeman,
Schmidt-Kraepelin, Utke, *Social Welfare in Budget Aggregation*, arXiv:2602.23027v2, §2, p. 4,
PDF p. 5): voter `i` reports a vote `p_i ∈ Δ(m−1) = {v ∈ [0,1]^m | Σ_j v_j = 1}`.

**Formalization Note** Voters are `Fin n` and alternatives `Fin m` (0-based indices for the
paper's `[n]`, `[m]`); `Δ(m−1)` is Mathlib's `stdSimplex ℝ (Fin m)`. The paper always has
`n ≥ 1` and `m ≥ 2`; every notion below that quantifies over profiles assumes this. -/
abbrev Profile (n m : ℕ) := Fin n → stdSimplex ℝ (Fin m)

/-- The vote `p_{i,j}` of voter `i` on alternative `j`. -/
def vote {n m : ℕ} (P : Profile n m) (i : Fin n) (j : Fin m) : ℝ := (P i).1 j

/-- The values of a finite list in nondecreasing order. -/
noncomputable def sortedVals (l : List ℝ) : List ℝ := l.insertionSort (· ≤ ·)

/-- `μ^k_j` (§2, p. 4, PDF p. 5): for `k ∈ [n]`, the `k`-th smallest element among
`{p_{i,j} | i ∈ [n]}` (counted with multiplicity), and `μ^0_j = 0` (the convention of §3.2,
p. 8, and of the proofs of Theorems 2 and 5).

**Formalization Note** The `k`-th smallest value is entry `k − 1` of the nondecreasingly sorted
list of the `n` votes on `j`. Values of `k > n` are never used (the junk value is `0`). -/
noncomputable def mu {n m : ℕ} (P : Profile n m) (k : ℕ) (j : Fin m) : ℝ :=
  if k = 0 then 0 else (sortedVals (List.ofFn fun i => vote P i j)).getD (k - 1) 0

/-- A **budget-aggregation mechanism** (§2, p. 4, PDF p. 5) is a family of maps
`A_{n,m} : 𝒫_{n,m} → Δ(m−1)`, one for each `n ∈ ℕ` and `m ≥ 2`.

**Formalization Note** A `Mechanism` is a family of maps from profiles to vectors in `ℝ^m` for
all `n, m`; `IsMechanism A` says that it lands in `Δ(m−1)` for every `n ≥ 1` and `m ≥ 2` (the
values for `n = 0` or `m < 2` are never used). Keeping the simplex condition as a predicate lets
the paper's claim "GreedyDecomp is a budget aggregation mechanism" (Proposition 3) be a theorem
rather than a construction. -/
def Mechanism := ∀ {n m : ℕ}, Profile n m → Fin m → ℝ

/-- `A` maps every profile with `n ≥ 1` voters and `m ≥ 2` alternatives into `Δ(m−1)`. -/
def IsMechanism (A : Mechanism) : Prop :=
  ∀ (n m : ℕ), 1 ≤ n → 2 ≤ m → ∀ P : Profile n m, A P ∈ stdSimplex ℝ (Fin m)

end BudgetWelfare


