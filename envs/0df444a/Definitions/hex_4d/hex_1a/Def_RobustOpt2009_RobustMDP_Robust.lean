-- Prove2me | Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust
-- name    : RobustOpt2009_RobustMDP_Robust
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T00:29:59.024807+00:00
-- url     : https://prove2.me/theorems/4d1a864a-1c29-51e5-8948-bba996ec505c
-- title:
--   Finite-horizon robust MDP with rectangular uncertainty (Ben-Tal–El Ghaoui–Nemirovski Ch. 13)
-- statement:
--   This module fixes the finite-horizon robust Markov decision model of Ben-Tal, El Ghaoui and Nemirovski, Chapter 13. It declares the same constants as the inline definitions in the statement of `RobustOpt2009.RobustMDP.robust_dynamic_programming`, so that statements about the model can import them.
--
--   **Data.** There are $n$ states, $m$ actions and decision times $t=0,\dots,N-1$. A control $u$ assigns an action $u_t(i)$ to every time and state, and a transition family $p$ assigns a row $p^a_{ti}\in\mathbb R^n$ to every time, state and action. The data consist of stage costs $c_t(i,a)$ and terminal costs $c_N(i)$.
--
--   **Forward distributions and cost.** Starting from a vector $q$ at stage $s$, the distribution is held at $q$ up to time $s$ and then evolves by
--   $$q_{t+1}(j)=\sum_{i}q_t(i)\,p_{ti}^{u_t(i)}(j),\qquad s\le t<N.$$
--   The expected cost from $s$ is
--   $$C_s(u,p;q)=\sum_{t=s}^{N-1}\sum_i q_t(i)\,c_t(i,u_t(i))+\sum_i q_N(i)\,c_N(i).$$
--   The point mass $\delta_i$ is the $i$-th unit vector.
--
--   **Robust model.** A model adds, for every $(t,i,a)$, a nonempty closed set $P^a_{ti}$ of probability vectors. A nature policy chooses one row from each set, independently: this is rectangular uncertainty. The worst cost $\sup_p C_s(u,p;q)$ is taken over all nature policies.
--
--   **Recursions.** The robust recursion (13.3.1) is
--   $$v_N=c_N,\qquad v_t(i)=\min_{a}\Big[c_t(i,a)+\sup_{p\in P^a_{ti}}\sum_j p(j)v_{t+1}(j)\Big].$$
--   For a fixed control $u$, the policy recursion (13.3.4) is
--   $$v^u_N=c_N,\qquad v^u_t(i)=c_t(i,u_t(i))+\sup_{p\in P^{u_t(i)}_{ti}}\sum_j p(j)v^u_{t+1}(j).$$
--   A control is *greedy*, rule (13.3.2), if $u_t(i)$ minimizes the bracket in (13.3.1). A nature policy has *worst rows*, rule (13.3.3), if every chosen row attains the supremum against $v_{t+1}$.
--
--   **Formalization Note** Times are natural numbers, and the recursions return the terminal vector for $t\ge N$. The supremum is the real `sSup` of the image of the row set.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Ch. 13: eq. (13.1.1), (13.1.3), Sections 13.2-13.3, Theorem 13.3.1, eqs. (13.3.1)-(13.3.4), pp. 343-350. https://doi.org/10.1515/9781400831050

import Mathlib

namespace RobustOpt2009.RobustMDP
namespace Robust

abbrev Control (n m N : ℕ) := Fin N → Fin n → Fin m
abbrev Transition (n m N : ℕ) := Fin N → Fin n → Fin m → Fin n → ℝ

structure Data (n m N : ℕ) where
  cost : Fin N → Fin n → Fin m → ℝ
  terminal : Fin n → ℝ

/-- Forward state distribution from distribution q at stage s. Stages before s
hold q fixed; after N the distribution is held fixed. Only s ≤ t ≤ N is used. -/
noncomputable def dist {n m N : ℕ} (u : Control n m N) (P : Transition n m N)
    (s : ℕ) (q : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => q
  | t + 1 => if h : t < N then
      if s ≤ t then fun j => ∑ i, dist u P s q t i * P ⟨t, h⟩ i (u ⟨t, h⟩ i) j
      else q
    else dist u P s q t

/-- Expected cost from s through N, defined by forward distributions, not Bellman values. -/
noncomputable def costFrom {n m N : ℕ} (D : Data n m N) (u : Control n m N)
    (P : Transition n m N) (s : ℕ) (q : Fin n → ℝ) : ℝ :=
  (∑ t : Fin N, if s ≤ t.val then
    ∑ i, dist u P s q t.val i * D.cost t i (u t i) else 0) +
  ∑ i, dist u P s q N i * D.terminal i

def pointMass {n : ℕ} (i : Fin n) : Fin n → ℝ := fun j => if j = i then 1 else 0

/-- Time-dependent rectangular uncertainty; no convexity or sign condition on costs. -/
structure Model (n m N : ℕ) extends Data n m N where
  rows : Fin N → Fin n → Fin m → Set (Fin n → ℝ)
  rows_nonempty : ∀ t i a, (rows t i a).Nonempty
  rows_closed : ∀ t i a, IsClosed (rows t i a)
  rows_simplex : ∀ t i a, rows t i a ⊆ stdSimplex ℝ (Fin n)

abbrev Nature {n m N : ℕ} (M : Model n m N) :=
  {P : Transition n m N // ∀ t i a, P t i a ∈ M.rows t i a}

/-- The expression inside the minimum in (13.3.1). -/
noncomputable def actionValue {n m N : ℕ} (M : Model n m N)
    (t : Fin N) (i : Fin n) (a : Fin m) (v : Fin n → ℝ) : ℝ :=
  M.cost t i a + sSup ((fun p : Fin n → ℝ => ∑ j, p j * v j) '' M.rows t i a)

/-- Backward recursion (13.3.1). The theorem identifies it with the independent game value. -/
noncomputable def robustValue {n m N : ℕ} (M : Model n m N) (t : ℕ) : Fin n → ℝ :=
  if h : t < N then fun i => ⨅ a : Fin m, actionValue M ⟨t, h⟩ i a (robustValue M (t + 1))
  else M.terminal
termination_by N - t

/-- Fixed-policy backward recursion (13.3.4). -/
noncomputable def policyValue {n m N : ℕ} (M : Model n m N)
    (u : Control n m N) (t : ℕ) : Fin n → ℝ :=
  if h : t < N then fun i => actionValue M ⟨t, h⟩ i (u ⟨t, h⟩ i) (policyValue M u (t + 1))
  else M.terminal
termination_by N - t

/-- Worst cost over the full product of admissible nature rows. -/
noncomputable def worstCost {n m N : ℕ} (M : Model n m N) (u : Control n m N)
    (s : ℕ) (q : Fin n → ℝ) : ℝ :=
  sSup (Set.range fun P : Nature M => costFrom M.toData u P.val s q)

/-- Rule (13.3.2). -/
def Greedy {n m N : ℕ} (M : Model n m N) (u : Control n m N) : Prop :=
  ∀ (t : Fin N) (i : Fin n) (a : Fin m),
    actionValue M t i (u t i) (robustValue M (t.val + 1)) ≤
      actionValue M t i a (robustValue M (t.val + 1))

/-- Rule (13.3.3): every selected row actually attains the row maximum. -/
def WorstRows {n m N : ℕ} (M : Model n m N) (P : Nature M) : Prop :=
  ∀ (t : Fin N) (i : Fin n) (a : Fin m),
    IsGreatest ((fun p : Fin n → ℝ => ∑ j, p j * robustValue M (t.val + 1) j) '' M.rows t i a)
      (∑ j, P.val t i a j * robustValue M (t.val + 1) j)

end Robust

end RobustOpt2009.RobustMDP


