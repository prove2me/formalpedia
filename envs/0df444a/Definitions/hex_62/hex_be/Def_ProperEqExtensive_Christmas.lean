-- Prove2me | Definitions.hex_62.hex_be.Def_ProperEqExtensive_Christmas
-- name    : ProperEqExtensive_Christmas
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T20:46:26.924679+00:00
-- url     : https://prove2.me/theorems/62be2d20-1814-5193-8c49-53d8fdca0891
-- title:
--   Matching pennies on Christmas day (sequence form)
-- statement:
--   "Matching pennies on Christmas day" is a two-player zero-sum extensive-form game due to Miltersen and Sørensen (2008), written here in sequence form.
--
--   Player 1 first chooses Heads or Tails, and then chooses whether to offer a gift of \$1 (Gift / NoGift). Player 2 observes only whether the gift was offered, and then guesses Heads or Tails. Player 2 receives
--
--   1. \$2 if the guess is right and the gift was offered,
--   2. \$1 if the guess is right and no gift was offered,
--   3. \$1 if the guess is wrong and the gift was offered,
--   4. \$0 if the guess is wrong and no gift was offered.
--
--   Player 1 pays this amount, so the game is zero-sum.
--
--   In sequence form, player 1 has the sequences $\varnothing, H, T, HG, HN, TG, TN$: the root, Heads, Tails, and the four Heads/Tails–Gift/NoGift pairs. Player 2 has the sequences $\varnothing, (G,H), (G,T), (N,H), (N,T)$, one Heads/Tails pair at each of its two information sets. The utility of each player is the multilinear function
--
--   $$u_i(x,y)=\sum_{\text{leaves }z}\mathrm{pay}_i(z)\,x[\sigma_1(z)]\,y[\sigma_2(z)] .$$
--
--   The definition also fixes the profile $x^\star$ singled out in the source. Player 1 plays Heads and Tails with probability $\tfrac12$ each and never offers the gift, so $x^\star_1=(1,\tfrac12,\tfrac12,0,\tfrac12,0,\tfrac12)$. Player 2 guesses uniformly at both information sets, so $x^\star_2=(1,\tfrac12,\tfrac12,\tfrac12,\tfrac12)$.
--
--   This game illustrates the gap between quasi-perfect and normal-form proper equilibria: $x^\star$ is the only sensible equilibrium.
--
--   **Formalization Note** Leaves with payoff $0$ are omitted from the list of terms, since they do not affect the utilities. The definition provides `p1`, `p2` (the tree-form decision problems), `game` (the `EFG`) and `xstar`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Appendix A and Figure 2, p. 19 (PDF p. 21); game due to Miltersen and Sørensen (2008), Computing a quasi-perfect equilibrium of a two-player game.

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

noncomputable section

namespace ProperEqExtensive.Christmas

open ProperEqExtensive

/-- Player 1's tree-form decision problem in "matching pennies on Christmas day": sequences
`0 = ∅`, `1 = H`, `2 = T`, `3 = H·Gift`, `4 = H·NoGift`, `5 = T·Gift`, `6 = T·NoGift`; decision
points `0` (Heads/Tails at the root), `1` (Gift/NoGift after Heads), `2` (Gift/NoGift after Tails). -/
abbrev p1 : TFDP where
  m := 7
  k := 3
  root := 0
  parent := ![0, 1, 2]
  dec := ![none, some 0, some 0, some 1, some 1, some 2, some 2]
  dec_eq_none_iff := by decide
  actions_nonempty := by decide
  depth := ![0, 1, 1, 2, 2, 2, 2]
  depth_lt := by decide

/-- Player 2's tree-form decision problem: sequences `0 = ∅`, `1 = (Gift, Heads)`,
`2 = (Gift, Tails)`, `3 = (NoGift, Heads)`, `4 = (NoGift, Tails)`; decision points `0` (the
information set after observing Gift) and `1` (after observing NoGift). -/
abbrev p2 : TFDP where
  m := 5
  k := 2
  root := 0
  parent := ![0, 0]
  dec := ![none, some 0, some 0, some 1, some 1]
  dec_eq_none_iff := by decide
  actions_nonempty := by decide
  depth := ![0, 1, 1, 1, 1]
  depth_lt := by decide

/-- The players' decision problems. -/
abbrev T : Fin 2 → TFDP
  | 0 => p1
  | 1 => p2

/-- The pair of last sequences of a leaf. -/
abbrev sq (s1 : Fin 7) (s2 : Fin 5) : ∀ i : Fin 2, Fin (T i).m
  | 0 => s1
  | 1 => s2

/-- A leaf at which player 2 receives `r` dollars from player 1 (zero-sum). -/
abbrev leaf (r : ℚ) (s1 : Fin 7) (s2 : Fin 5) : EFGTerm 2 T := ⟨![-r, r], sq s1 s2⟩

/-- "Matching pennies on Christmas day" (Miltersen–Sørensen 2008; Figure 2 of arXiv:2602.10096):
player 2 receives `2` (guess right, gift), `1` (right, no gift), `1` (wrong, gift), `0` (wrong,
no gift); leaves with zero payoff are omitted. -/
abbrev game : EFG where
  n := 2
  T := T
  terms := [leaf 2 3 1, leaf 1 3 2, leaf 1 4 3, leaf 1 5 1, leaf 2 5 2, leaf 1 6 4]

/-- The sensible equilibrium: player 1 plays Heads/Tails with probability `1/2` each and never
gives the gift; player 2 plays Heads/Tails with probability `1/2` at both information sets. -/
abbrev xstar : game.Profile
  | 0 => ![1, 1 / 2, 1 / 2, 0, 1 / 2, 0, 1 / 2]
  | 1 => ![1, 1 / 2, 1 / 2, 1 / 2, 1 / 2]

end ProperEqExtensive.Christmas


