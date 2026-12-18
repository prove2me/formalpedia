-- Prove2me | Definitions.hex_6a.hex_27.Def_BudgetWelfare_Axioms
-- name    : BudgetWelfare_Axioms
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:22:00.639908+00:00
-- url     : https://prove2.me/theorems/6a270515-55e3-5927-a2ed-ce50a636d4b8
-- title:
--   Neutrality, Pareto optimality and truthfulness
-- statement:
--   A mechanism is **neutral** if permuting the alternatives in all votes by $\sigma$ permutes the outcome in the same way: $A((p_i\circ\sigma)_i) = A(P)\circ\sigma$. For a profile $P$, $a$ **Pareto dominates** $a'$ if $u_i(a) \ge u_i(a')$ for every voter and $u_i(a) > u_i(a')$ for some voter; $a \in \Delta(m-1)$ is **Pareto optimal** if no $b \in \Delta(m-1)$ Pareto dominates it, and a mechanism is Pareto-optimal if all its outputs are. A mechanism is **truthful** if for every $n$, $m \ge 2$, $P$, voter $i$ and misreport $p'_i \in \Delta(m-1)$, $u_i(A(P)) \ge u_i(A(p'_i, P_{-i}))$, utilities taken with the true vote $p_i$.
-- source:
--   Cembrano, Freeman, Schmidt-Kraepelin, Utke, Social Welfare in Budget Aggregation, arXiv:2602.23027v2, §2, p. 5 (PDF p. 6)

import Mathlib
import Definitions.hex_3e.hex_23.Def_BudgetWelfare_Welfare

namespace BudgetWelfare

/-- The profile obtained from `P` by permuting the alternatives in every vote by `σ`:
voter `i` reports `p_i ∘ σ`. -/
def Profile.permAlt {n m : ℕ} (σ : Equiv.Perm (Fin m)) (P : Profile n m) : Profile n m :=
  fun i => ⟨fun j => vote P i (σ j),
    ⟨fun j => (P i).2.1 (σ j), by
      have h := (P i).2.2
      rw [← h]
      exact Equiv.sum_comp σ (fun j => (P i).1 j)⟩⟩

/-- A mechanism is **neutral** (§2, p. 5, PDF p. 6) if a permutation of the alternatives in all
individual reports permutes the outcome in the same way: `A((p_i ∘ σ)_i) = A(P) ∘ σ`, for every
`n ≥ 1`, `m ≥ 2`, profile `P` and permutation `σ` of `[m]`. -/
def Neutral (A : Mechanism) : Prop :=
  ∀ (n m : ℕ), 1 ≤ n → 2 ≤ m → ∀ (P : Profile n m) (σ : Equiv.Perm (Fin m)),
    A (P.permAlt σ) = fun j => A P (σ j)

/-- For a profile `P`, the allocation `a` **Pareto dominates** `a'` (§2, p. 5, PDF p. 6) if
`u_i(a) ≥ u_i(a')` for all voters `i` and `u_i(a) > u_i(a')` for at least one voter. -/
def ParetoDominates {n m : ℕ} (P : Profile n m) (a a' : Fin m → ℝ) : Prop :=
  (∀ i, utility P i a' ≤ utility P i a) ∧ ∃ i, utility P i a' < utility P i a

/-- An allocation `a ∈ Δ(m−1)` is **Pareto optimal** for `P` (§2, p. 5, PDF p. 6) if it is not
Pareto dominated by any other allocation `b ∈ Δ(m−1)`. -/
def IsParetoOptimal {n m : ℕ} (P : Profile n m) (a : Fin m → ℝ) : Prop :=
  ∀ b ∈ stdSimplex ℝ (Fin m), ¬ ParetoDominates P b a

/-- A mechanism is **Pareto-optimal** if it returns a Pareto-optimal allocation on every profile
with `n ≥ 1` voters and `m ≥ 2` alternatives. -/
def ParetoOptimalMech (A : Mechanism) : Prop :=
  ∀ (n m : ℕ), 1 ≤ n → 2 ≤ m → ∀ P : Profile n m, IsParetoOptimal P (A P)

/-- A mechanism is **truthful** (§2, p. 5, PDF p. 6) if for every `n ∈ ℕ`, `m ≥ 2`, profile
`P ∈ 𝒫_{n,m}`, voter `i` and misreport `p'_i ∈ Δ(m−1)`, `u_i(A(P)) ≥ u_i(A(p'_i, P_{−i}))`,
where utilities are measured with the true vote `p_i`. -/
def Truthful (A : Mechanism) : Prop :=
  ∀ (n m : ℕ), 1 ≤ n → 2 ≤ m → ∀ (P : Profile n m) (i : Fin n) (p' : stdSimplex ℝ (Fin m)),
    utility P i (A (Function.update P i p')) ≤ utility P i (A P)

end BudgetWelfare


