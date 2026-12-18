-- Prove2me | Definitions.hex_67.hex_62.Def_TimePriorityAuction_IsPureNE
-- name    : TimePriorityAuction_IsPureNE
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:14:16.516535+00:00
-- url     : https://prove2.me/theorems/6762e79b-7b3b-5ea5-8d02-a7f7bdd8b6eb
-- title:
--   Pure-strategy Nash equilibrium of a game with real strategies in a set S
-- statement:
--   A profile $x$ of a game with players $\iota$, common strategy set $S\subseteq\mathbb R$ and payoffs $u_i(x)$ is a pure-strategy Nash equilibrium when every $x_i\in S$ and for every player $i$ and every $y\in S$, $u_i(y, x_{-i})\le u_i(x)$ (no profitable unilateral deviation to any strategy). This general notion underlies every equilibrium of the paper (strategy set $[0,\infty)$ for efforts and bids).
-- source:
--   arXiv:2512.10094v3, Section 3, p. 10

import Mathlib

set_option autoImplicit false

namespace TimePriorityAuction

/-- A pure-strategy Nash equilibrium of a game in which every player `i : ι` chooses a real
strategy from the common strategy set `S` and receives payoff `u i x` at the profile `x`
(arXiv:2512.10094v3, Section 3, p. 10: "symmetric pure-strategy Nash equilibria").

`x` is an equilibrium when every `x i` lies in `S` and no player gains by a unilateral deviation
to *any* strategy `y ∈ S` (global best response, not a vanishing derivative). -/
def IsPureNE {ι : Type*} [DecidableEq ι] (S : Set ℝ) (u : ι → (ι → ℝ) → ℝ) (x : ι → ℝ) :
    Prop :=
  (∀ i, x i ∈ S) ∧ ∀ i, ∀ y ∈ S, u i (Function.update x i y) ≤ u i x

end TimePriorityAuction


