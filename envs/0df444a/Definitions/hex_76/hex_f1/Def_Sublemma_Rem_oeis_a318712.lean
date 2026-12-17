-- Prove2me | Definitions.hex_76.hex_f1.Def_Sublemma_Rem_oeis_a318712
-- name    : Sublemma_Rem_oeis_a318712
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:23:42.521485+00:00
-- url     : https://prove2.me/theorems/76f11af9-6224-58af-98ea-54d1e887832c
-- title:
--   Helpers for oeis:a318712
-- statement:
--   Lean definitions for A318712: Numbers k for which a riffle shuffle permutation with two or more packets permutes.
--
--   Source: https://oeis.org/A318712
-- source:
--   https://oeis.org/A318712

import Mathlib

set_option autoImplicit false

namespace Problem

/-- The shuffle of a deck of m * s cards cut into m packets of s cards, on positions from 0. -/
def shuffle (m s x : ℕ) : ℕ := (x % s) * m + x / s

/-- A318712: some cut into m packets (2 <= m < k, m divides k) puts all cards but the first
and last into one cycle: the cycle of position 1 has exactly k - 2 elements. -/
def isTerm (k : ℕ) : Prop :=
  ∃ m ∈ Nat.divisors k, 2 ≤ m ∧ m < k ∧
    (shuffle m (k / m))^[k - 2] 1 = 1 ∧
    ∀ t ∈ Finset.Ico 1 (k - 2), (shuffle m (k / m))^[t] 1 ≠ 1

instance : DecidablePred isTerm := fun k => by unfold isTerm; infer_instance

/-- A225184: primes p with a primitive root that divides p + 1. -/
def isA225184 (p : ℕ) : Prop :=
  p.Prime ∧ ∃ r ∈ Nat.divisors (p + 1), r ^ (p - 1) % p = 1 ∧
    ∀ t ∈ Finset.Ico 1 (p - 1), r ^ t % p ≠ 1

instance : DecidablePred isA225184 := fun p => by unfold isA225184; infer_instance

end Problem


