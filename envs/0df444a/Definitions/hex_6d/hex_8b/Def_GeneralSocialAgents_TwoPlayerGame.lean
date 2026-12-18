-- Prove2me | Definitions.hex_6d.hex_8b.Def_GeneralSocialAgents_TwoPlayerGame
-- name    : GeneralSocialAgents_TwoPlayerGame
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:55:07.234127+00:00
-- url     : https://prove2.me/theorems/6d8b4203-899a-53c9-b242-6619361fc92c
-- title:
--   Two-player games in pure strategies: best responses and pure-strategy Nash equilibrium
-- statement:
--   A two-player normal-form game with action sets $A$ and $B$ is given by payoff functions $u_1,u_2:A\times B\to\mathbb R$. An action $a$ is a best response of player 1 to $b$ if $u_1(a',b)\le u_1(a,b)$ for all $a'$; $b$ is a best response of player 2 to $a$ if $u_2(a,b')\le u_2(a,b)$ for all $b'$. A pure profile $(a,b)$ is a (pure-strategy) Nash equilibrium if each action is a best response to the other.
--
--   Differences from the source:
--   - generalization: the paper uses only the symmetric 11-20 game with action set {11,…,20} → an arbitrary two-player normal-form game with possibly different action types and real payoffs; reason: the paper's game is exactly the specialization instantiated by `moneyRequestGame`
-- source:
--   arXiv:2508.17407v5, §3.1, p. 13 (PDF 14)

import Mathlib

/-!
# General Social Agents (arXiv:2508.17407v5): two-player games in pure strategies

The general object behind the §3.1 claim (p. 13, PDF 14): a two-player normal-form game given by
the two payoff functions, best responses, and pure-strategy Nash equilibria.
-/

namespace GeneralSocialAgents

/-- A two-player normal-form game with action sets `A` (player 1) and `B` (player 2):
`u₁ a b` and `u₂ a b` are the payoffs of players 1 and 2 at the pure profile `(a, b)`. -/
structure TwoPlayerGame (A B : Type*) where
  /-- Payoff of player 1 at the profile `(a, b)`. -/
  u₁ : A → B → ℝ
  /-- Payoff of player 2 at the profile `(a, b)`. -/
  u₂ : A → B → ℝ

namespace TwoPlayerGame

variable {A B : Type*}

/-- `a` is a best response of player 1 to player 2's action `b`: no action of player 1 earns
strictly more against `b`. -/
def IsBestResponse₁ (G : TwoPlayerGame A B) (a : A) (b : B) : Prop :=
  ∀ a' : A, G.u₁ a' b ≤ G.u₁ a b

/-- `b` is a best response of player 2 to player 1's action `a`. -/
def IsBestResponse₂ (G : TwoPlayerGame A B) (a : A) (b : B) : Prop :=
  ∀ b' : B, G.u₂ a b' ≤ G.u₂ a b

/-- The pure profile `(a, b)` is a (pure-strategy) Nash equilibrium: each action is a best
response to the other. -/
def IsPureNashEquilibrium (G : TwoPlayerGame A B) (a : A) (b : B) : Prop :=
  G.IsBestResponse₁ a b ∧ G.IsBestResponse₂ a b

end TwoPlayerGame

end GeneralSocialAgents


