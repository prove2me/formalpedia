-- Prove2me | Definitions.hex_74.hex_79.Def_Scott1980_Neighborhood_Definition81
-- name    : Scott1980_Neighborhood_Definition81
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T09:42:11.032438+00:00
-- url     : https://prove2.me/theorems/747926c6-968a-5f31-ae4b-b3364f0eb996
-- title:
--   Definition81
-- statement:
--   Definitions and structural lemmas for Definition81, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition81.lean

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
set_option autoImplicit true
namespace Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {E : NeighborhoodSystem α}
def IsRetraction (a : ApproximableMap E E) : Prop := a.comp a = a
end Scott1980.Neighborhood


