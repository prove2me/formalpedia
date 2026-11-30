-- Prove2me | Definitions.hex_7b.hex_f9.Def_Scott1980_Neighborhood_Exercise314
-- name    : Scott1980_Neighborhood_Exercise314
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T05:55:04.63459+00:00
-- url     : https://prove2.me/theorems/7bf93f75-3a57-5b1c-9ebd-e9b73e0b1f26
-- title:
--   Exercise314
-- statement:
--   Definitions and structural lemmas for Exercise314, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise314.lean

import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
set_option autoImplicit true
namespace Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} (V : NeighborhoodSystem α)
def diag : ApproximableMap V (prod V V) := paired (idMap V) (idMap V)
end Scott1980.Neighborhood


