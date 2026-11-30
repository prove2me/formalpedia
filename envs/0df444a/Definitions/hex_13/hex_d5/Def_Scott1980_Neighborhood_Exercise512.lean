-- Prove2me | Definitions.hex_13.hex_d5.Def_Scott1980_Neighborhood_Exercise512
-- name    : Scott1980_Neighborhood_Exercise512
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T09:11:24.386129+00:00
-- url     : https://prove2.me/theorems/13d5a2e4-0b7e-58a8-849f-619f8d87bc57
-- title:
--   Exercise512
-- statement:
--   Definitions and structural lemmas for Exercise512, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise512.lean

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_be.hex_2e.Def_Scott1980_Neighborhood_Exercise326
set_option autoImplicit true
namespace Scott1980.Neighborhood.Exercise512
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
open Scott1980.Neighborhood.Exercise326 (cond TD)
variable {α : Type*} (V : NeighborhoodSystem α)
  (p : ApproximableMap V TD) (f : ApproximableMap V V)
def bodyMap : ApproximableMap (prod (funSpace V V) V) V :=
  (cond V).comp
    (paired (p.comp (proj₁ (funSpace V V) V))
      (paired
        ((evalMap V V).comp
          (paired (proj₀ (funSpace V V) V) (f.comp (proj₁ (funSpace V V) V))))
        (proj₁ (funSpace V V) V)))
def Wop : ApproximableMap (funSpace V V) (funSpace V V) := curry (bodyMap V p f)
def whileFix : (funSpace V V).Element := (Wop V p f).fixElement
def whileMap : ApproximableMap V V := toApproxMap (whileFix V p f)


