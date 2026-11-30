-- Prove2me | Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
-- name    : Scott1980_Neighborhood_Exercise414
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T15:16:35.494315+00:00
-- url     : https://prove2.me/theorems/04dbb11d-3938-5769-9809-b270965cb084
-- title:
--   Exercise414
-- statement:
--   Definitions and structural lemmas for Exercise414, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise414.lean

import Mathlib.Data.Set.Basic
import Mathlib.Order.Monotone.Basic
set_option autoImplicit true
namespace Scott1980.Neighborhood.Exercise414
variable {A : Type*}
def gfpSet (f : Set A → Set A) : Set A := {a | ∃ x : Set A, x ⊆ f x ∧ a ∈ x}
def lfpSet (f : Set A → Set A) : Set A := {a | ∀ x : Set A, f x ⊆ x → a ∈ x}
end Scott1980.Neighborhood.Exercise414


