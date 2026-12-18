-- Prove2me | Definitions.hex_5e.hex_0e.Def_ScreeningFrontiers_DownwardICProgram
-- name    : ScreeningFrontiers_DownwardICProgram
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:04.105633+00:00
-- url     : https://prove2.me/theorems/5e0e6233-3836-5037-a85c-2139809ca333
-- title:
--   The finite program (Downward-IC) (§4.2)
-- statement:
--   Types $t_1<\dots<t_n$ with full-support probabilities $\mu_i$, weights $\lambda_i\ge0$ nonincreasing with $\sum\mu_i\lambda_i\le1$, a nonempty compact $A\subseteq\mathbb R$, $v$ continuous, nondecreasing in $t$, strict increasing differences. Maximize $\sum_i\mu_i(\lambda_i(v(a_i,t_i)-p_i)+p_i)$ over $a\in A^n$, $p\in\mathbb R^n$ subject to downward IC ($v(a_i,t_i)-p_i\ge v(a_j,t_i)-p_j$ for $i>j$) and IR.
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, Section 4.2, p. 25

import Mathlib

open Set

namespace ScreeningFrontiers

variable {n : ℕ}

/-- The standing assumptions of the finite-type program (Downward-IC) (arXiv:2602.20087v2,
Section 4.2, p. 25): types `t₁ < ⋯ < tₙ` (`t` strictly increasing); a type distribution `µ` with
full support (`µ i > 0`, `∑ µ = 1`, "without loss", p. 25); redistributive welfare weights
(`λ(tᵢ) ≥ 0`, nonincreasing in `i`, `∑ µ λ ≤ 1`); a nonempty compact allocation space `A ⊆ ℝ`; and
a value `v(a,t)` continuous on `A × T`, nondecreasing in `t`, with strict increasing differences
on `A × T` (the hypotheses of Theorem 5 restricted to the finite `T`).

**Formalization Note.** Nonemptiness of `A` only excludes the degenerate allocation space with no
allocation. -/
def IsFiniteProgramSetting (v : ℝ → ℝ → ℝ) (A : Set ℝ) (t μ lam : Fin n → ℝ) : Prop :=
  IsCompact A ∧ A.Nonempty ∧ StrictMono t ∧ (∀ i, 0 < μ i) ∧ ∑ i, μ i = 1 ∧
    (∀ i, 0 ≤ lam i) ∧ Antitone lam ∧ ∑ i, μ i * lam i ≤ 1 ∧
    ContinuousOn (fun z : ℝ × ℝ => v z.1 z.2) (A ×ˢ range t) ∧
    (∀ a ∈ A, Monotone fun i => v a (t i)) ∧
    (∀ a ∈ A, ∀ a' ∈ A, a < a' → ∀ i j : Fin n, i < j →
      v a' (t i) - v a (t i) < v a' (t j) - v a (t j))

/-- Feasibility in (Downward-IC) (arXiv:2602.20087v2, p. 25): allocations in `A`, all downward
IC constraints `v(aᵢ,tᵢ) − pᵢ ≥ v(aⱼ,tᵢ) − pⱼ` for `i > j`, and all IR constraints
`v(aᵢ,tᵢ) − pᵢ ≥ 0`. -/
def ProgFeasible (v : ℝ → ℝ → ℝ) (A : Set ℝ) (t : Fin n → ℝ) (a p : Fin n → ℝ) : Prop :=
  (∀ i, a i ∈ A) ∧ (∀ i j, j < i → v (a j) (t i) - p j ≤ v (a i) (t i) - p i) ∧
    (∀ i, 0 ≤ v (a i) (t i) - p i)

/-- The objective of (Downward-IC): `∑ᵢ µ(tᵢ)(λ(tᵢ)(v(aᵢ,tᵢ) − pᵢ) + pᵢ)`. -/
def progObjective (v : ℝ → ℝ → ℝ) (t μ lam : Fin n → ℝ) (a p : Fin n → ℝ) : ℝ :=
  ∑ i, μ i * (lam i * (v (a i) (t i) - p i) + p i)

/-- `(a, p)` is an optimal solution of (Downward-IC): feasible, and its objective is at least that
of every feasible `(a', p')`. -/
def IsProgOptimal (v : ℝ → ℝ → ℝ) (A : Set ℝ) (t μ lam : Fin n → ℝ) (a p : Fin n → ℝ) : Prop :=
  ProgFeasible v A t a p ∧
    ∀ a' p', ProgFeasible v A t a' p' → progObjective v t μ lam a' p' ≤ progObjective v t μ lam a p

end ScreeningFrontiers


