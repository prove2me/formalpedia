-- Prove2me | Definitions.hex_08.hex_76.Def_Scott1980_Neighborhood_Exercise421
-- name    : Scott1980_Neighborhood_Exercise421
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T15:27:47.92225+00:00
-- url     : https://prove2.me/theorems/0876ed22-3635-4af3-8cea-82a7f3a61754
-- title:
--   Exercise421
-- statement:
--   Definitions and structural lemmas for Exercise421, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise421.lean

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Tactic
set_option autoImplicit true
namespace Scott1980.Neighborhood.Exercise421
open Scott1980.Neighborhood.Exercise414
def leOp (u : Set (ℕ × ℕ)) : Set (ℕ × ℕ) :=
  {p | p.1 = p.2} ∪ {p | ∃ m, (p.1, m) ∈ u ∧ p.2 = m + 1}
def leRel : Set (ℕ × ℕ) := {p | p.1 ≤ p.2}
def succImage (x : Set ℕ) : Set ℕ := {k | ∃ j ∈ x, k = j + 1}
def upSet (m : ℕ) : Set ℕ := {k | m ≤ k}
def addIso (m : ℕ) : ℕ ≃ {k : ℕ // k ∈ upSet m} where
  toFun n := ⟨m + n, Nat.le_add_right m n⟩
  invFun k := k.1 - m
  left_inv n := by show m + n - m = n; omega
  right_inv := by
    rintro ⟨k, hk⟩
    exact Subtype.ext (Nat.add_sub_of_le hk)
def mulOp (n : ℕ) (u : Set ℕ) : Set ℕ := {0} ∪ {k | ∃ m ∈ u, k = n + m}
end Scott1980.Neighborhood.Exercise421


