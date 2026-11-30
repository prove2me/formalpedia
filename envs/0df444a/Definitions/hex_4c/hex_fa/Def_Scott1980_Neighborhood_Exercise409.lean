-- Prove2me | Definitions.hex_4c.hex_fa.Def_Scott1980_Neighborhood_Exercise409
-- name    : Scott1980_Neighborhood_Exercise409
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T09:34:28.815125+00:00
-- url     : https://prove2.me/theorems/4cfa2089-5fff-5a17-ac3c-303f701f94b0
-- title:
--   Exercise409
-- statement:
--   Definitions and structural lemmas for Exercise409, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise409.lean

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
set_option autoImplicit true
namespace Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*}
def bigPsi (V : NeighborhoodSystem α) :
    ApproximableMap (funSpace (funSpace V V) V) (funSpace (funSpace V V) V) :=
  curry ((evalMap V V).comp
    (paired (proj₁ (funSpace (funSpace V V) V) (funSpace V V)) (evalMap (funSpace V V) V)))
end Scott1980.Neighborhood


