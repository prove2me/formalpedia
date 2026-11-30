-- Prove2me | Definitions.hex_85.hex_e6.Def_Scott1980_Neighborhood_Exercise417
-- name    : Scott1980_Neighborhood_Exercise417
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T15:21:52.31605+00:00
-- url     : https://prove2.me/theorems/85e66cf2-24d1-51cc-b335-062e12cc049e
-- title:
--   Exercise417
-- statement:
--   Definitions and structural lemmas for Exercise417, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise417.lean

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Nat.Defs
set_option autoImplicit true
namespace Scott1980.Neighborhood.Exercise417
open Pointwise
open Scott1980.Neighborhood.Exercise414
variable {S : Type*} [Monoid S]
def F (a b : S) (x : Set S) : Set S := {1} ∪ {a, b} ∪ x * x
theorem base_subset_F (a b : S) (x : Set S) : {1} ∪ {a, b} ⊆ F a b x :=
  Set.subset_union_left
theorem self_mul_subset_F (a b : S) (x : Set S) : x * x ⊆ F a b x :=
  Set.subset_union_right
theorem one_mem_F (a b : S) (x : Set S) : (1 : S) ∈ F a b x :=
  base_subset_F a b x (Set.mem_union_left _ rfl)
def preFixSubmonoid (a b : S) {x : Set S} (hx : F a b x ⊆ x) : Submonoid S where
  carrier := x
  one_mem' := hx (one_mem_F a b x)
  mul_mem' := by
    intro s t hs ht
    exact hx (self_mul_subset_F a b x (Set.mul_mem_mul hs ht))
end Scott1980.Neighborhood.Exercise417


