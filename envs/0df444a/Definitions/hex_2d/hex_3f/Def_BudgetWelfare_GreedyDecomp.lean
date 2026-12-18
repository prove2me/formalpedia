-- Prove2me | Definitions.hex_2d.hex_3f.Def_BudgetWelfare_GreedyDecomp
-- name    : BudgetWelfare_GreedyDecomp
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:17:26.669261+00:00
-- url     : https://prove2.me/theorems/2d3f587a-3629-5d77-8991-c4390765b217
-- title:
--   GreedyDecomp (Algorithm 1)
-- statement:
--   **GreedyDecomp** (Algorithm 1): start with $\tilde a = 0$ and budgets $b_i = 1/n$. For $k = 1,\dots,n$ (outer iterations), set $\tau^\star = 0$ and, while $\tau^\star \ne 1$ (inner iterations): for each $j$ let $N^+_j = \arg\max\{p_{i,j} : b_i > 0,\ p_{i,j} > \tilde a_j\}$ (all maximizers); choose $\tau^\star \le 1$ maximal with $b_i \ge \sum_j \pi_{i,j}(\tau^\star)$ for all $i$, where $\pi_{i,j}(\tau) = \max\big(0, \frac{\min(\mu^k_j, \tau) - \tilde a_j}{|N^+_j|}\big)$ for $i \in N^+_j$ and $0$ otherwise; then $b_i \leftarrow b_i - \sum_j \pi_{i,j}(\tau^\star)$ and $\tilde a_j \leftarrow \tilde a_j + \sum_i \pi_{i,j}(\tau^\star)$. The output is the final $\tilde a$.
--
--   **Formalization Note** $\tau^\star$ is the supremum of the feasible proposals $\tau \le 1$ (a maximum, the payments being continuous and nondecreasing in $\tau$). The `while` loop is the partial loop of the paper: its result is the state after the first inner iteration with $\tau^\star = 1$; if that never happened the state would be left unchanged. Proposition 3 states that every loop terminates (`GreedyTerminates`). Decomposability is not built into the definition.
-- source:
--   Cembrano, Freeman, Schmidt-Kraepelin, Utke, Social Welfare in Budget Aggregation, arXiv:2602.23027v2, §3.2, Algorithm 1, pp. 8–9 (PDF pp. 9–10)

import Mathlib
import Definitions.hex_98.hex_30.Def_BudgetWelfare_Model

namespace BudgetWelfare

/-- The state of **GreedyDecomp** (Algorithm 1, §3.2, p. 9, PDF p. 10): the current allocation
`ã ∈ ℝ^m` and the remaining voter budgets `b ∈ ℝ^n`. -/
structure GreedyState (n m : ℕ) where
  /-- the current allocation `ã` -/
  a : Fin m → ℝ
  /-- the remaining budgets `b_i` -/
  b : Fin n → ℝ

/-- Lines 1–2 of Algorithm 1: `ã ← 0` and `b_i ← 1/n`. -/
noncomputable def greedyInit (n m : ℕ) : GreedyState n m := ⟨fun _ => 0, fun _ => 1 / (n : ℝ)⟩

/-- The voters with positive remaining budget voting strictly above `ã_j`:
`{i ∈ [n] | b_i > 0 and p_{i,j} > ã_j}`. -/
noncomputable def greedyEligible {n m : ℕ} (P : Profile n m) (s : GreedyState n m) (j : Fin m) :
    Finset (Fin n) :=
  Finset.univ.filter (fun i => 0 < s.b i ∧ s.a j < vote P i j)

/-- Line 6 of Algorithm 1: `N⁺_j = argmax {p_{i,j} : i ∈ [n] s.t. b_i > 0 and p_{i,j} > ã_j}`,
the set of **all** maximizers (empty if no voter is eligible). -/
noncomputable def greedyNplus {n m : ℕ} (P : Profile n m) (s : GreedyState n m) (j : Fin m) :
    Finset (Fin n) :=
  (greedyEligible P s j).filter (fun i => ∀ i' ∈ greedyEligible P s j, vote P i' j ≤ vote P i j)

/-- Line 7 of Algorithm 1: the payment of voter `i` on alternative `j` for the proposal `τ` in
outer iteration `k`: `π_{i,j}(τ) = max(0, (min(μ^k_j, τ) − ã_j)/|N⁺_j|)` if `i ∈ N⁺_j` and
`π_{i,j}(τ) = 0` otherwise. -/
noncomputable def greedyPayment {n m : ℕ} (P : Profile n m) (k : ℕ) (s : GreedyState n m)
    (τ : ℝ) (i : Fin n) (j : Fin m) : ℝ :=
  if i ∈ greedyNplus P s j then
    max 0 ((min (mu P k j) τ - s.a j) / ((greedyNplus P s j).card : ℝ))
  else 0

/-- Line 7 of Algorithm 1: `τ⋆ ≤ 1` maximal such that `b_i ≥ Σ_{j ∈ [m]} π_{i,j}(τ⋆)` for all
voters `i`.

**Formalization Note** `τ⋆` is the supremum of the feasible proposals `τ ≤ 1`; the payments are
continuous and nondecreasing in `τ`, so the feasible set is a closed down-set and the supremum is
its maximum (the set contains every `τ ≤ 0` while the budgets are nonnegative). -/
noncomputable def greedyTauStar {n m : ℕ} (P : Profile n m) (k : ℕ) (s : GreedyState n m) : ℝ :=
  sSup {τ : ℝ | τ ≤ 1 ∧ ∀ i, ∑ j, greedyPayment P k s τ i j ≤ s.b i}

/-- Lines 6–11 of Algorithm 1 (one inner iteration of outer iteration `k`): compute `N⁺_j` and
`τ⋆`, then `b_i ← b_i − Σ_j π_{i,j}(τ⋆)` and `ã_j ← ã_j + Σ_i π_{i,j}(τ⋆)`, all payments taken
at the state before the update. -/
noncomputable def greedyInnerStep {n m : ℕ} (P : Profile n m) (k : ℕ) (s : GreedyState n m) :
    GreedyState n m :=
  ⟨fun j => s.a j + ∑ i, greedyPayment P k s (greedyTauStar P k s) i j,
   fun i => s.b i - ∑ j, greedyPayment P k s (greedyTauStar P k s) i j⟩

/-- The state after `r` inner iterations of outer iteration `k`, started from `s`. -/
noncomputable def greedyInnerIter {n m : ℕ} (P : Profile n m) (k : ℕ) (s : GreedyState n m) :
    ℕ → GreedyState n m
  | 0 => s
  | r + 1 => greedyInnerStep P k (greedyInnerIter P k s r)

/-- The `while τ⋆ ≠ 1` loop of outer iteration `k` started from `s` terminates: some inner
iteration computes `τ⋆ = 1`. -/
def GreedyInnerTerminates {n m : ℕ} (P : Profile n m) (k : ℕ) (s : GreedyState n m) : Prop :=
  ∃ r, greedyTauStar P k (greedyInnerIter P k s r) = 1

open Classical in
/-- Lines 4–12 of Algorithm 1: the inner `while τ⋆ ≠ 1` loop of outer iteration `k`. Inner
iterations are performed until the first one whose `τ⋆` equals `1` (that iteration is still
performed).

**Formalization Note** The loop is the partial `while` loop of the paper: its result is defined
through the first inner iteration with `τ⋆ = 1`. If the loop did not terminate, the state `s` is
returned unchanged (junk); Proposition 3 states that the loop always terminates
(`GreedyTerminates`). -/
noncomputable def greedyInnerLoop {n m : ℕ} (P : Profile n m) (k : ℕ) (s : GreedyState n m) :
    GreedyState n m :=
  if h : GreedyInnerTerminates P k s then greedyInnerStep P k (greedyInnerIter P k s (Nat.find h))
  else s

/-- The state after outer iterations `1, …, k` of Algorithm 1 (line 3). -/
noncomputable def greedyOuter {n m : ℕ} (P : Profile n m) : ℕ → GreedyState n m
  | 0 => greedyInit n m
  | k + 1 => greedyInnerLoop P (k + 1) (greedyOuter P k)

/-- Every inner loop of Algorithm 1 on `P` terminates (outer iterations `k = 1, …, n`). -/
def GreedyTerminates {n m : ℕ} (P : Profile n m) : Prop :=
  ∀ k < n, GreedyInnerTerminates P (k + 1) (greedyOuter P k)

/-- **GreedyDecomp** (Algorithm 1, §3.2, pp. 8–9, PDF pp. 9–10): the final allocation `ã` after
the outer iterations `k = 1, …, n`. -/
noncomputable def greedyDecomp : Mechanism := fun {n _} P => (greedyOuter P n).a

end BudgetWelfare


