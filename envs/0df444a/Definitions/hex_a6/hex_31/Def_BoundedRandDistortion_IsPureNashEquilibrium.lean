-- Prove2me | Definitions.hex_a6.hex_31.Def_BoundedRandDistortion_IsPureNashEquilibrium
-- name    : BoundedRandDistortion_IsPureNashEquilibrium
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:10:06.620308+00:00
-- url     : https://prove2.me/theorems/a6317423-e93c-5b6b-af52-35cf17f63c5d
-- title:
--   Pure-strategy Nash equilibria of two-player games
-- statement:
--   In a two-player game where Alice picks $a$, Bob picks $b$ and the payoffs are $u_A(a,b)$, $u_B(a,b)$, the pair $(a,b)$ is a pure-strategy Nash equilibrium when no player gains by a unilateral deviation: $u_A(a',b)\le u_A(a,b)$ and $u_B(a,b')\le u_B(a,b)$ for all $a',b'$.
-- source:
--   arXiv:2602.08871v2, Sections 2.4.1-2.4.2, PDF p. 12-13

import Mathlib

set_option autoImplicit false

namespace BoundedRandDistortion

/-- A pure-strategy Nash equilibrium `(a, b)` of a two-player game in which Alice chooses
`a : X`, Bob chooses `b : Y`, and their payoffs are `uA a b` and `uB a b`: neither player
gains by a unilateral deviation. -/
def IsPureNashEquilibrium {X Y : Type*} (uA uB : X → Y → ℝ) (a : X) (b : Y) : Prop :=
  (∀ a' : X, uA a' b ≤ uA a b) ∧ ∀ b' : Y, uB a b' ≤ uB a b

end BoundedRandDistortion


