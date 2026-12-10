-- Prove2me | Definitions.hex_cc.hex_ca.Def_LeeHildebrand2026_Defs
-- name    : LeeHildebrand2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:23:26.667557+00:00
-- url     : https://prove2.me/theorems/ccca0f61-cb85-55cd-b2e1-a57f45dd8a58
-- title:
--   eSGM note: two-player games, sampled equilibria and the pricing problem
-- statement:
--   Mixed strategies as probability vectors; support on a sample; expected payoff of a bimatrix game; payoff of a pure row strategy against a belief; Nash equilibrium (the set Phi); equilibrium of the sampled game on S1 x S2 viewed in the original game (the set Phi_S); feasibility of the pricing problem PR(S) of Definition def:pricing; strict domination by a mixed strategy; the payoff matrices of Example ex:main and Example ex:pure.
-- source:
--   H. Lee and R. Hildebrand, A Note on 'Equilibrium Identification and Selection in Finite Games': Counterexamples to Completeness and a Corrected Termination Certificate, arXiv:2612.13689v1 (2026), Sections 2 to 4 (setting, Examples ex:main and ex:pure, Definition def:pricing)

import Mathlib

/-!
# Definitions for Lee and Hildebrand (2026), a note on the exhaustive sample generation method

H. Lee and R. Hildebrand, "A Note on 'Equilibrium Identification and Selection in Finite
Games': Counterexamples to Completeness and a Corrected Termination Certificate",
arXiv:2612.13689.

Two-player finite games in bimatrix form. Player 1 chooses a row `i : Fin m`, player 2 a
column `j : Fin n`; `A i j` is the payoff of player 1 and `B i j` the payoff of player 2.
-/

namespace LeeHildebrand2026

open Finset

variable {m n : ℕ}

/-- A mixed strategy on `Fin n`: a probability vector. -/
def IsMixed {k : ℕ} (x : Fin k → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1

/-- `x` puts zero weight outside `S`. -/
def SupportedOn {k : ℕ} (x : Fin k → ℝ) (S : Finset (Fin k)) : Prop :=
  ∀ i, i ∉ S → x i = 0

/-- Expected payoff `∑ᵢ ∑ⱼ xᵢ yⱼ M i j` of the payoff matrix `M` at the mixed profile `(x, y)`. -/
def payoff (M : Fin m → Fin n → ℝ) (x : Fin m → ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * y j * M i j

/-- Payoff of the row player's pure strategy `i` against the belief `μ` over columns. -/
def rowPay (M : Fin m → Fin n → ℝ) (i : Fin m) (μ : Fin n → ℝ) : ℝ :=
  ∑ j, μ j * M i j

/-- Mixed Nash equilibrium of the bimatrix game `(A, B)` (the set `Φ`). -/
def IsNash (A B : Fin m → Fin n → ℝ) (x : Fin m → ℝ) (y : Fin n → ℝ) : Prop :=
  IsMixed x ∧ IsMixed y ∧
    (∀ x', IsMixed x' → payoff A x' y ≤ payoff A x y) ∧
    (∀ y', IsMixed y' → payoff B x y' ≤ payoff B x y)

/-- Equilibrium of the sampled game on `S₁ × S₂` (the set `Φ_S`), viewed as a profile of the
original game: both strategies are supported on the sample, and no player gains by deviating
to a mixed strategy supported on their own sampled strategies. -/
def IsSampledNash (A B : Fin m → Fin n → ℝ) (S₁ : Finset (Fin m)) (S₂ : Finset (Fin n))
    (x : Fin m → ℝ) (y : Fin n → ℝ) : Prop :=
  IsMixed x ∧ IsMixed y ∧ SupportedOn x S₁ ∧ SupportedOn y S₂ ∧
    (∀ x', IsMixed x' → SupportedOn x' S₁ → payoff A x' y ≤ payoff A x y) ∧
    (∀ y', IsMixed y' → SupportedOn y' S₂ → payoff B x y' ≤ payoff B x y)

/-- The pricing problem `PR(S)` (Definition `def:pricing`) of the player whose payoff matrix is
`M`, with the player's own strategy as the first index: it is feasible when some unsampled
strategy `x ∉ S` and some belief `μ` over the competitor's strategies satisfy
`Π(x, μ) ≥ Π(s, μ)` for every sampled `s ∈ S`. For player 2 of `(A, B)` use the transpose
`fun j i => B i j`. -/
def PricingFeasible {a b : ℕ} (M : Fin a → Fin b → ℝ) (S : Finset (Fin a)) : Prop :=
  ∃ x, x ∉ S ∧ ∃ μ : Fin b → ℝ, IsMixed μ ∧ ∀ s ∈ S, rowPay M s μ ≤ rowPay M x μ

/-- The row strategy `x` is strictly dominated by a mixed strategy `σ`: against every pure
strategy `j` of the competitor, `σ` earns strictly more than `x`. -/
def StrictlyDominated {a b : ℕ} (M : Fin a → Fin b → ℝ) (x : Fin a) : Prop :=
  ∃ σ : Fin a → ℝ, IsMixed σ ∧ ∀ j, M x j < ∑ k, σ k * M k j

/-! ## Example 1 (`ex:main`): the three-item knapsack game, strategies `t₀, t₁, t₂, t₃` -/

/-- Payoffs of player 1 in Example 1. -/
def ex1A : Fin 4 → Fin 4 → ℝ :=
  ![![0, 0, 0, 0], ![-1, 5, -1, -1], ![2, 2, 0, 2], ![1, 1, 1, 7]]

/-- Payoffs of player 2 in Example 1. -/
def ex1B : Fin 4 → Fin 4 → ℝ :=
  ![![0, 0, 1, 4], ![0, 3, 1, 4], ![0, 0, 5, 4], ![0, 0, 1, -2]]

/-! ## Example 2 (`ex:pure`): the two-item knapsack game, strategies `t₀, t₁, t₂` -/

/-- Payoffs of player 1 in Example 2. -/
def ex2A : Fin 3 → Fin 3 → ℝ :=
  ![![0, 0, 0], ![-5, 1, -5], ![-3, -3, 2]]

/-- Payoffs of player 2 in Example 2. -/
def ex2B : Fin 3 → Fin 3 → ℝ :=
  ![![0, 3, 2], ![0, -4, 2], ![0, 3, 9]]

end LeeHildebrand2026


