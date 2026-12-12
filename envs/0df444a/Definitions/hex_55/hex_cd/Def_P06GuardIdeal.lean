-- Prove2me | Definitions.hex_55.hex_cd.Def_P06GuardIdeal
-- name    : P06GuardIdeal
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-12T19:17:15.62194+00:00
-- url     : https://prove2.me/theorems/55cdbe5a-6dc4-5f28-904d-0cc7ef2f78cb
-- title:
--   Polynomial guard families, elimination and a slot-linear padded lift
-- statement:
--   For finite guard families in a commutative coefficient ring, the actual slots are $g_i X^{a_i}$ and $h_j(1-X)^{b_j}$. Elimination means contracting the generated ideal along the constant-polynomial map. Pad each side to its own maximum exponent before combining the two input representations. The lift is linear in the supplied slots.
-- source:
--   P06, complementary guard groups and formal elimination, 12 December 2026, 11:45 UTC.

import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Ring

namespace P06GuardIdeal
open Polynomial
variable {R I J : Type} [CommRing R]

/-- The two families of slots use complementary factors in one fresh variable. -/
noncomputable def slots (g : I → R) (h : J → R) (a : I → ℕ) (b : J → ℕ) : I ⊕ J → R[X]
  | .inl i => C (g i) * X ^ a i
  | .inr j => C (h j) * (1 - X) ^ b j

noncomputable def elim (g : I → R) (h : J → R) (a : I → ℕ) (b : J → ℕ) : Ideal R :=
  Ideal.comap C (Ideal.span (Set.range (slots g h a b)))

noncomputable def pad [Fintype I] (u : I → R) (a : I → ℕ) (q : R[X]) (i : I) :=
  C (u i) * q ^ (Finset.univ.sup a - a i)

/-- Each given slot is multiplied by a source-independent coefficient. -/
noncomputable def lift [Fintype I] [Fintype J] (a : I → ℕ) (b : J → ℕ)
    (u : I → R) (v : J → R) (U V : R[X]) (z : I ⊕ J → R[X]) : R[X] :=
  U * (∑ i, pad u a X i * z (.inl i)) + V * (∑ j, pad v b (1-X) j * z (.inr j))
end P06GuardIdeal


