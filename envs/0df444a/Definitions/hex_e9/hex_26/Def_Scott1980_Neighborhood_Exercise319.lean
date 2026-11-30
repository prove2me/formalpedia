-- Prove2me | Definitions.hex_e9.hex_26.Def_Scott1980_Neighborhood_Exercise319
-- name    : Scott1980_Neighborhood_Exercise319
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T05:40:02.240049+00:00
-- url     : https://prove2.me/theorems/e9263a5c-6439-5b82-aeea-1b31ca1c1b8c
-- title:
--   Exercise319
-- statement:
--   Definitions and structural lemmas for Exercise319, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise319.lean

import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
set_option autoImplicit true
namespace Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ α' β' : Type*}
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}
variable {V₀' : NeighborhoodSystem α'} {V₁' : NeighborhoodSystem β'}
def prodMap (f : ApproximableMap V₀ V₀') (g : ApproximableMap V₁ V₁') :
    ApproximableMap (prod V₀ V₁) (prod V₀' V₁') :=
  paired (f.comp (proj₀ V₀ V₁)) (g.comp (proj₁ V₀ V₁))
end Scott1980.Neighborhood


