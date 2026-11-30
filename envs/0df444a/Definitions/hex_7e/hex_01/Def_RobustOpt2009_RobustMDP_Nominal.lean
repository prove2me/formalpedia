-- Prove2me | Definitions.hex_7e.hex_01.Def_RobustOpt2009_RobustMDP_Nominal
-- name    : RobustOpt2009_RobustMDP_Nominal
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T01:05:02.172844+00:00
-- url     : https://prove2.me/theorems/7e0109b0-98a6-5396-a1c8-0aa204696eaa
-- title:
--   Finite-horizon nominal MDP: expected cost and Bellman recursion (13.1.8)
-- statement:
--   This module fixes the nominal finite-horizon model of Ben-Tal, El Ghaoui and Nemirovski, Section 13.1. It declares the same constants as the inline definitions in the statement of `RobustOpt2009.RobustMDP.nominal_dynamic_programming` (Theorem 13.1.4), so that statements about the model can import them.
--
--   **Data.** There are $n$ states, $m$ actions and decision times $t=0,\dots,N-1$. A control $u$ assigns an action $u_t(i)$ to every time and state, and a transition family $p$ assigns a row $p^a_{ti}\in\mathbb R^n$ to every time, state and action. The data consist of stage costs $c_t(i,a)$ and terminal costs $c_N(i)$.
--
--   **Forward distributions and cost.** Starting from a vector $q$ at stage $s$, the distribution is held at $q$ up to time $s$ and then evolves by (13.1.3):
--   $$q_{t+1}(j)=\sum_{i}q_t(i)\,p_{ti}^{u_t(i)}(j),\qquad s\le t<N.$$
--   The expected cost (13.1.1) from $s$ is
--   $$C_s(u,p;q)=\sum_{t=s}^{N-1}\sum_i q_t(i)\,c_t(i,u_t(i))+\sum_i q_N(i)\,c_N(i).$$
--   The point mass $\delta_i$ is the $i$-th unit vector.
--
--   **Bellman recursion.** The nominal recursion (13.1.8) is
--   $$v_N=c_N,\qquad v_t(i)=\min_a\Big[c_t(i,a)+\sum_j p^a_{ti}(j)\,v_{t+1}(j)\Big].$$
--   A control is *greedy*, rule (13.1.7), if $u_t(i)$ attains this minimum against $v_{t+1}$.
--
--   **Formalization Note** Times are natural numbers, and the recursion returns the terminal vector for $t\ge N$.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Chapter 13, Section 13.1: eqs. (13.1.1), (13.1.3), (13.1.7), (13.1.8), Theorems 13.1.2 and 13.1.4, pp. 343-346. https://doi.org/10.1515/9781400831050

import Mathlib

namespace RobustOpt2009.RobustMDP
namespace Nominal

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

/-- Nominal recursion (13.1.8), with terminal value c_N. -/
noncomputable def nominalValue {n m N : ℕ} (D : Data n m N)
    (P : Transition n m N) (t : ℕ) : Fin n → ℝ :=
  if h : t < N then fun i =>
    ⨅ a : Fin m, D.cost ⟨t, h⟩ i a + ∑ j, P ⟨t, h⟩ i a j * nominalValue D P (t + 1) j
  else D.terminal
termination_by N - t

/-- The action selection rule (13.1.7), evaluated at the recursive value function. -/
def NominalGreedy {n m N : ℕ} (D : Data n m N) (P : Transition n m N)
    (u : Control n m N) : Prop :=
  ∀ (t : Fin N) (i : Fin n) (a : Fin m),
    D.cost t i (u t i) + ∑ j, P t i (u t i) j * nominalValue D P (t.val + 1) j ≤
    D.cost t i a + ∑ j, P t i a j * nominalValue D P (t.val + 1) j

end Nominal

end RobustOpt2009.RobustMDP


