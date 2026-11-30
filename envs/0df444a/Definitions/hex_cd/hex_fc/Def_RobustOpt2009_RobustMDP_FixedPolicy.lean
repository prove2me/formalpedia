-- Prove2me | Definitions.hex_cd.hex_fc.Def_RobustOpt2009_RobustMDP_FixedPolicy
-- name    : RobustOpt2009_RobustMDP_FixedPolicy
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T01:05:25.661679+00:00
-- url     : https://prove2.me/theorems/cdfc0208-8e95-4e8a-ac54-e51af6062278
-- title:
--   Finite-horizon MDP: forward distributions and expected cost (fixed policies)
-- statement:
--   This module fixes the fixed-policy finite-horizon model of Ben-Tal, El Ghaoui and Nemirovski, Section 13.1. It declares the same constants as the inline definitions in the statement of `RobustOpt2009.RobustMDP.expected_cost_lp` (Theorem 13.1.2), so that statements about the model can import them.
--
--   **Data.** There are $n$ states, $m$ actions and decision times $t=0,\dots,N-1$. A control $u$ assigns an action $u_t(i)$ to every time and state, and a transition family $p$ assigns a row $p^a_{ti}\in\mathbb R^n$ to every time, state and action. The data consist of stage costs $c_t(i,a)$ and terminal costs $c_N(i)$.
--
--   **Forward distributions and cost.** Starting from a vector $q$ at stage $s$, the distribution is held at $q$ up to time $s$ and then evolves by (13.1.3):
--   $$q_{t+1}(j)=\sum_{i}q_t(i)\,p_{ti}^{u_t(i)}(j),\qquad s\le t<N.$$
--   The expected cost (13.1.1) from $s$ is
--   $$C_s(u,p;q)=\sum_{t=s}^{N-1}\sum_i q_t(i)\,c_t(i,u_t(i))+\sum_i q_N(i)\,c_N(i).$$
--   The point mass $\delta_i$ is the $i$-th unit vector.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Chapter 13, Section 13.1: eqs. (13.1.1), (13.1.3), (13.1.7), (13.1.8), Theorems 13.1.2 and 13.1.4, pp. 343-346. https://doi.org/10.1515/9781400831050

import Mathlib

namespace RobustOpt2009.RobustMDP
namespace FixedPolicy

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

end FixedPolicy

end RobustOpt2009.RobustMDP


