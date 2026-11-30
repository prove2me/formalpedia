-- Prove2me | Definitions.hex_59.hex_63.Def_Scott1980_Neighborhood_Proposition54
-- name    : Scott1980_Neighborhood_Proposition54
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T09:35:44.313317+00:00
-- url     : https://prove2.me/theorems/59635f8f-8e9b-5936-a627-7b457849f548
-- title:
--   Proposition54
-- statement:
--   Definitions and structural lemmas for Proposition54, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition54.lean

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
set_option autoImplicit true
namespace Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
namespace ApproximableMap
def section₂ (τ : ApproximableMap (prod V V) V) (x : V.Element) : ApproximableMap V V :=
  toApproxMap ((curry τ).toElementMap x)
def pfix (τ : ApproximableMap (prod V V) V) : ApproximableMap V V :=
  (fixMap V).comp (curry τ)
def recOp (τ : ApproximableMap (prod V V) V) : ApproximableMap (funSpace V V) (funSpace V V) :=
  curry (τ.comp (paired (proj₁ (funSpace V V) V) (evalMap V V)))
end ApproximableMap
end Scott1980.Neighborhood


