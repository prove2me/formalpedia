-- Prove2me | Definitions.hex_34.hex_b9.Def_DelegUnique_IsZeroSumValue
-- name    : DelegUnique_IsZeroSumValue
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:56:29.9979+00:00
-- url     : https://prove2.me/theorems/34b92d6b-c9d6-5959-97c5-4108c5cd133a
-- title:
--   Finite two-player zero-sum games: value and maximin strategies
-- statement:
--   A zero-sum game with finite pure-strategy sets $S_1, S_2$ and payoffs $\pi_1 = -\pi_2 = \pi$ (Appendix B, p. 37). Mixed strategies are distributions; $\pi_1(\sigma_1, s_2) = \sum_{s_1} \sigma_1(s_1)\pi(s_1, s_2)$ and $\pi_1(s_1, \sigma_2) = \sum_{s_2} \sigma_2(s_2) \pi(s_1, s_2)$. A number $V$ is **the value** when player 1 has a mixed strategy with $\pi_1(\sigma_1, s_2) \ge V$ for all $s_2$ and player 2 has one with $\pi_1(s_1, \sigma_2) \le V$ for all $s_1$; then $V = \max_{\sigma_1}\min_{s_2} \pi_1 = \min_{\sigma_2}\max_{s_1} \pi_1$. A **maximin strategy** of player 1 is a $\sigma_1$ with $\pi_1(\sigma_1, s_2) \ge V$ for all $s_2$; of player 2 (who maximizes $\pi_2 = -\pi_1$), a $\sigma_2$ with $\pi_1(s_1, \sigma_2) \le V$ for all $s_1$.
-- source:
--   Fedor Sandomirskiy and Ben Wincelberg, Delegation in Strategic Environments and Equilibrium Uniqueness, arXiv:2602.21470v1, Appendix B, p. 37

import Mathlib

/-!
# Finite two-player zero-sum games: value and maximin strategies

Sandomirskiy and Wincelberg, arXiv:2602.21470v1, Appendix B, p. 37 (Theorem B.1, Corollary B.1):
a zero-sum game with finite pure-strategy sets `S₁, S₂` and payoffs `π₁ = −π₂ = π`.
-/

namespace DelegUnique

open Finset

noncomputable section

variable {S₁ S₂ : Type*} [Fintype S₁] [Fintype S₂]

/-- A mixed strategy on a finite set: nonnegative weights summing to one. -/
def IsMixed {X : Type*} [Fintype X] (σ : X → ℝ) : Prop :=
  (∀ x, 0 ≤ σ x) ∧ ∑ x, σ x = 1

/-- `π₁(σ₁, s₂) = ∑_{s₁} σ₁(s₁) π(s₁, s₂)`. -/
def payoffRow (π : S₁ → S₂ → ℝ) (σ₁ : S₁ → ℝ) (s₂ : S₂) : ℝ :=
  ∑ s₁, σ₁ s₁ * π s₁ s₂

/-- `π₁(s₁, σ₂) = ∑_{s₂} σ₂(s₂) π(s₁, s₂)`. -/
def payoffCol (π : S₁ → S₂ → ℝ) (s₁ : S₁) (σ₂ : S₂ → ℝ) : ℝ :=
  ∑ s₂, σ₂ s₂ * π s₁ s₂

/-- `V` is the **value** of the zero-sum game with payoff `π = π₁ = −π₂` to player 1: player 1 has
a mixed strategy guaranteeing at least `V` against every pure strategy of player 2, and player 2
has a mixed strategy holding player 1 to at most `V` against every pure strategy of player 1
(so `V = max_{σ₁} min_{s₂} π₁(σ₁, s₂) = min_{σ₂} max_{s₁} π₁(s₁, σ₂)`). -/
def IsZeroSumValue (π : S₁ → S₂ → ℝ) (V : ℝ) : Prop :=
  (∃ σ₁, IsMixed σ₁ ∧ ∀ s₂, V ≤ payoffRow π σ₁ s₂) ∧
    ∃ σ₂, IsMixed σ₂ ∧ ∀ s₁, payoffCol π s₁ σ₂ ≤ V

/-- A maximin strategy of player 1 in the game with value `V`: `π₁(σ₁, s₂) ≥ V` for all `s₂`. -/
def IsMaximin₁ (π : S₁ → S₂ → ℝ) (V : ℝ) (σ₁ : S₁ → ℝ) : Prop :=
  IsMixed σ₁ ∧ ∀ s₂, V ≤ payoffRow π σ₁ s₂

/-- A maximin strategy of player 2 (it maximizes `π₂ = −π₁` in the worst case):
`π₁(s₁, σ₂) ≤ V` for all `s₁`. -/
def IsMaximin₂ (π : S₁ → S₂ → ℝ) (V : ℝ) (σ₂ : S₂ → ℝ) : Prop :=
  IsMixed σ₂ ∧ ∀ s₁, payoffCol π s₁ σ₂ ≤ V

end

end DelegUnique


