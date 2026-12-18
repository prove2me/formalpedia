-- Prove2me | Definitions.hex_18.hex_b1.Def_DelegUnique_inducedGame
-- name    : DelegUnique_inducedGame
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:57:18.946023+00:00
-- url     : https://prove2.me/theorems/18b1edba-2552-59cb-9e24-b97db78274c4
-- title:
--   Induced games of a mixed profile, games of matching-pennies type, non-indifference
-- statement:
--   - The **induced game** of a mixed profile $\nu$ on a set $P$ of players with base profile $a_0$ (pp. 24–26, p. 40): its players are the members of $P$, player $k \in P$ has action set $\mathrm{supp}(\nu_k)$, every player outside $P$ is fixed at its action in $a_0$, and utilities are those of $G$. For $P = \{i, j\}$ and the others' mixed strategies the point masses at $a_0$ this is the paper's induced $2 \times 2$ game.
--   - A game of **matching-pennies type** (p. 23): a $2 \times 2$ game (two players with two actions each) with a unique Nash equilibrium, in which both players randomize (put positive probability on both actions).
--   - A game is **non-indifferent** if no player is totally indifferent among its actions: for every player there is a profile of the others against which two of its actions give it different utilities. In a $2 \times 2$ game: neither player is indifferent between its two actions against every action of the other. (Used in the corrected "if" direction of Proposition 4.3.)
-- source:
--   Fedor Sandomirskiy and Ben Wincelberg, Delegation in Strategic Environments and Equilibrium Uniqueness, arXiv:2602.21470v1, Section 4, pp. 23–26; Appendix C, p. 40

import Mathlib
import Definitions.hex_39.hex_1b.Def_DelegUnique_CCE

/-!
# Induced games, games of matching-pennies type, non-indifference

Sandomirskiy and Wincelberg, arXiv:2602.21470v1, Section 4: games of matching-pennies type
(p. 23), the induced `2 × 2` game of a Nash equilibrium in which two players mix (pp. 24–26 and
Appendix C, p. 40).
-/

namespace DelegUnique

open Classical

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

/-- The **induced game** of the mixed profile `ν` on the player set `P` with base profile `a₀`
(pp. 24–26, p. 40): its players are the members of `P`, player `k ∈ P` has the action set
`supp(ν_k)`, every player outside `P` is fixed at its action in `a₀`, and utilities are those of
`u`. For `P = {i, j}` and `ν_k = δ_{a₀ k}` for `k ∉ P` this is the paper's induced `2 × 2` game
of players `i, j` with action sets `supp ν_i`, `supp ν_j`. -/
def inducedGame (u : ι → (∀ i, A i) → ℝ) (P : Finset ι) (ν : ∀ i, A i → ℝ) (a₀ : ∀ i, A i) :
    (k : {l // l ∈ P}) → ((l : {l // l ∈ P}) → {b : A l.1 // ν l.1 b ≠ 0}) → ℝ :=
  fun k a' => u k.1 (fun l => if h : l ∈ P then (a' ⟨l, h⟩).1 else a₀ l)

section TwoByTwo

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {B : κ → Type*} [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)]

/-- A game of **matching-pennies type** (p. 23): a `2 × 2` game (two players, two actions each)
with a unique Nash equilibrium, in which both players randomize (each puts positive probability on
both of its actions). -/
def IsMatchingPenniesType (w : κ → (∀ k, B k) → ℝ) : Prop :=
  Fintype.card κ = 2 ∧ (∀ k, Fintype.card (B k) = 2) ∧
    ∃ ν : ∀ k, B k → ℝ, IsMixedProfile ν ∧ NE w = {productDist ν} ∧ ∀ k b, 0 < ν k b

/-- No player is **totally indifferent** among its own actions: for every player `k` there is a
profile of the others against which two of `k`'s actions give `k` different utilities. In a
`2 × 2` game: neither player is indifferent between its two actions against every action of the
other player. -/
def IsNonIndifferent (w : κ → (∀ k, B k) → ℝ) : Prop :=
  ∀ k : κ, ∃ (a : ∀ l, B l) (x y : B k),
    w k (Function.update a k x) ≠ w k (Function.update a k y)

end TwoByTwo

end

end DelegUnique


