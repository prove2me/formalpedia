-- Prove2me | Definitions.hex_b1.hex_7a.Def_Scott1980_Neighborhood_Definition79
-- name    : Scott1980_Neighborhood_Definition79
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T16:00:34.959133+00:00
-- url     : https://prove2.me/theorems/b17ab24d-a7bb-57f5-97c1-bb380e170399
-- title:
--   Definition79
-- statement:
--   Definitions and structural lemmas for Definition79, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition79.lean

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Definitions.hex_12.hex_e6.Def_Scott1980_Neighborhood_Exercise120
import Mathlib.Tactic
set_option autoImplicit true
namespace Scott1980.Neighborhood
namespace NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)
abbrev dagger : NeighborhoodSystem (Set α) := V.powerSystem
def PDmem (W : Set (Set α)) : Prop :=
  ∃ L : List (Set α), (∀ X ∈ L, V.mem X) ∧ W = ⋃ X ∈ L, V.upSet X
end NeighborhoodSystem
end Scott1980.Neighborhood


