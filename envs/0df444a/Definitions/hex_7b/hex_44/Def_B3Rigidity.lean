-- Prove2me | Definitions.hex_7b.hex_44.Def_B3Rigidity
-- name    : B3Rigidity
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-16T08:16:10.371942+00:00
-- url     : https://prove2.me/theorems/7b44ecef-be2e-5c45-aefc-f7fb51c10317
-- title:
--   B3 sets of integers
-- statement:
--   `B3Rigidity.IsB3 A` says that whenever $x + y + z = u + v + w$ with all six elements in the finite set $A \subseteq \mathbb{Z}$, $x$ is one of $u, v, w$. Quantified over all orders, and after cancelling, this is the usual $B_3$ condition: triples with equal sums agree up to permutation (see `B3Rigidity.isB3_iff`).
--
--   Source: Rasmus Østergaard, with assistance from ChatGPT, *A sharp sumset gap for B₃ sets* (2026). We found no earlier statement of the gap theorem in the literature; priority has not been established.
-- source:
--   Rasmus Østergaard (with assistance from ChatGPT), A sharp sumset gap for B3 sets, 2026

import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic.Ring

namespace B3Rigidity

/-- In an equality of triple sums, the first summand must occur on the other side.
Quantification over all orders and cancellation give uniqueness up to permutation. -/
def IsB3 (A : Finset ℤ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ u ∈ A, ∀ v ∈ A, ∀ w ∈ A,
    x + y + z = u + v + w → x = u ∨ x = v ∨ x = w

end B3Rigidity


