-- Prove2me | Definitions.hex_37.hex_4d.Def_Scott1980_Neighborhood_Exercise515
-- name    : Scott1980_Neighborhood_Exercise515
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T15:39:18.890056+00:00
-- url     : https://prove2.me/theorems/374df426-a7bc-52ad-8220-ad597305a434
-- title:
--   Exercise515
-- statement:
--   Definitions and structural lemmas for Exercise515, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise515.lean

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.FreeMonoid.Basic
set_option autoImplicit true
namespace Scott1980.Neighborhood.Exercise515
open Pointwise
open Scott1980.Neighborhood.Exercise414
variable {S : Type*} [Monoid S]
def kpow (z : Set S) : ℕ → Set S
  | 0 => 1
  | n + 1 => z * kpow z n
def star (z : Set S) : Set S := {s | ∃ n, s ∈ kpow z n}
def G (z v : Set S) (w : Set S) : Set S := z * w ∪ v
def parkA (a b : Set S) : Set S := a ∪ b * star a * b
def parkC (a b c d : Set S) : Set S := c ∪ b * star a * d
def parkX (a b c d : Set S) : Set S := star (parkA a b) * parkC a b c d
def parkY (a b c d : Set S) : Set S := star a * (b * parkX a b c d ∪ d)
end Scott1980.Neighborhood.Exercise515


