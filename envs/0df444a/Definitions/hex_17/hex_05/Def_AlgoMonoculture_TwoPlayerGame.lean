-- Prove2me | Definitions.hex_17.hex_05.Def_AlgoMonoculture_TwoPlayerGame
-- name    : AlgoMonoculture_TwoPlayerGame
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:01:00.315503+00:00
-- url     : https://prove2.me/theorems/17052457-3d2c-5b68-96af-756541b0885a
-- title:
--   Two-player games on a common finite action set: expected payoff, guaranteed payoff, mixed and pure Nash equilibrium
-- statement:
--   There are two players, $1$ and $2$, who choose actions from a common finite set $A$. A **two-player game** on $A$ gives each player $i\in\{1,2\}$ a payoff $u_i(a,b)\in\mathbb R$ at every action profile $(a,b)$, where player 1 plays $a$ and player 2 plays $b$.
--
--   A **mixed strategy** is a probability vector $\sigma\in\Delta(A)$, that is, $\sigma(a)\ge 0$ and $\sum_a\sigma(a)=1$.
--
--   - **Expected payoff.** When player 1 uses $\sigma_1$ and player 2 uses $\sigma_2$, and the two actions are drawn independently, player $i$'s expected payoff is
--   $$u_i(\sigma_1,\sigma_2)=\sum_{a\in A}\sum_{b\in A}\sigma_1(a)\,\sigma_2(b)\,u_i(a,b).$$
--   - **Own payoff.** $\mathrm{own}_i(\sigma,\tau)$ is player $i$'s expected payoff when player $i$ uses $\sigma$ and the other player uses $\tau$. For player 1 it is $u_1(\sigma,\tau)$; for player 2 it is $u_2(\tau,\sigma)$.
--   - **Guarantee.** Player $i$'s strategy $\sigma$ **guarantees** $c$ if $c\le \mathrm{own}_i(\sigma,\tau)$ for every mixed strategy $\tau$ of the other player.
--   - **Mixed Nash equilibrium.** $(\sigma_1,\sigma_2)$ is a mixed Nash equilibrium if both are mixed strategies, $u_1(\tau,\sigma_2)\le u_1(\sigma_1,\sigma_2)$ for every mixed strategy $\tau$, and $u_2(\sigma_1,\tau)\le u_2(\sigma_1,\sigma_2)$ for every mixed strategy $\tau$.
--   - **Pure Nash equilibrium.** An action profile $(a,b)$ is a pure Nash equilibrium if $u_1(a',b)\le u_1(a,b)$ for every action $a'$ and $u_2(a,b')\le u_2(a,b)$ for every action $b'$.
--
--   **Formalization Note.** Strategies are real vectors `A → ℝ`, and membership in `stdSimplex ℝ A` is required wherever the source speaks of a strategy. Deviations in the mixed Nash condition range over all mixed strategies.
-- source:
--   Gonzalo Ballestero, Hadi Hosseini, Samarth Khanna and Ran I. Shorrer, Strategic Algorithmic Monoculture: Experimental Evidence from Coordination Games, arXiv:2604.09502v3, Section 2, pp. 7-9 (PDF 8-10)

import Mathlib

namespace AlgoMonoculture

/-- The two players of the game, labelled `1` and `2` (Ballestero, Hosseini, Khanna and Shorrer,
*Strategic Algorithmic Monoculture*, arXiv:2604.09502v3, Section 2, p. 7 (PDF 8)). -/
inductive Player
  | one
  | two
  deriving DecidableEq

/-- A two-player normal-form game in which both players choose an action from the common action set
`A` (`A₁ = A₂ = A`, Section 2, p. 8, PDF 9). `u i a b` is the payoff of player `i` when player 1
plays `a` and player 2 plays `b`. -/
structure TwoPlayerGame (A : Type*) where
  /-- `u i a b`: payoff of player `i` at the action profile `(a, b)` (player 1 plays `a`). -/
  u : Player → A → A → ℝ

namespace TwoPlayerGame

variable {A : Type*} [Fintype A]

/-- The expected payoff of player `i` when player 1 uses the mixed strategy `σ₁` and player 2 the
mixed strategy `σ₂`, the two actions being drawn independently (the mixed extension, a bimatrix
expectation): `∑_a ∑_b σ₁(a) σ₂(b) u_i(a, b)`. Mixed strategies are probability vectors
`σ ∈ stdSimplex ℝ A`. -/
noncomputable def expectedPayoff (G : TwoPlayerGame A) (i : Player) (σ₁ σ₂ : A → ℝ) : ℝ :=
  ∑ a, ∑ b, σ₁ a * σ₂ b * G.u i a b

/-- The expected payoff of player `i` when player `i` uses the mixed strategy `σ` and the other
player uses `τ`: for player 1 the profile is `(σ, τ)`, for player 2 it is `(τ, σ)`. -/
noncomputable def ownPayoff (G : TwoPlayerGame A) : Player → (A → ℝ) → (A → ℝ) → ℝ
  | .one, σ, τ => G.expectedPayoff .one σ τ
  | .two, σ, τ => G.expectedPayoff .two τ σ

/-- Player `i`, using the mixed strategy `σ`, guarantees the expected payoff `c` if `σ` earns at
least `c` against every mixed strategy `τ` of the other player (maximin; Section 2, pp. 8-9,
PDF 9-10). -/
def Guarantees (G : TwoPlayerGame A) (i : Player) (σ : A → ℝ) (c : ℝ) : Prop :=
  ∀ τ ∈ stdSimplex ℝ A, c ≤ G.ownPayoff i σ τ

/-- A mixed Nash equilibrium: `(σ₁, σ₂)` is a profile of mixed strategies and no player can raise
their expected payoff by a unilateral change to any other mixed strategy. -/
def IsMixedNash (G : TwoPlayerGame A) (σ₁ σ₂ : A → ℝ) : Prop :=
  σ₁ ∈ stdSimplex ℝ A ∧ σ₂ ∈ stdSimplex ℝ A ∧
    (∀ τ ∈ stdSimplex ℝ A, G.expectedPayoff .one τ σ₂ ≤ G.expectedPayoff .one σ₁ σ₂) ∧
    (∀ τ ∈ stdSimplex ℝ A, G.expectedPayoff .two σ₁ τ ≤ G.expectedPayoff .two σ₁ σ₂)

/-- A pure Nash equilibrium: the action profile `(a, b)` (player 1 plays `a`, player 2 plays `b`)
admits no profitable unilateral deviation to another action. -/
def IsPureNash (G : TwoPlayerGame A) (a b : A) : Prop :=
  (∀ a' : A, G.u .one a' b ≤ G.u .one a b) ∧ (∀ b' : A, G.u .two a b' ≤ G.u .two a b)

end TwoPlayerGame

end AlgoMonoculture


