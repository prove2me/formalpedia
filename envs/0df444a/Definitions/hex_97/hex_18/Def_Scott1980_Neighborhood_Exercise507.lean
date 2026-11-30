-- Prove2me | Definitions.hex_97.hex_18.Def_Scott1980_Neighborhood_Exercise507
-- name    : Scott1980_Neighborhood_Exercise507
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T08:39:32.243652+00:00
-- url     : https://prove2.me/theorems/9718bdc4-4bbb-5a23-8418-8cc13f245b5a
-- title:
--   Exercise507
-- statement:
--   Definitions and structural lemmas for Exercise507, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise507.lean

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
set_option autoImplicit true
namespace Scott1980.Neighborhood.Exercise507
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
variable {α β γ δ : Type*}
  {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
  {V₂ : NeighborhoodSystem γ} {V₃ : NeighborhoodSystem δ}
def curry₃ (g : ApproximableMap (prod (prod V₀ V₁) V₂) V₃) :
    ApproximableMap V₀ (funSpace V₁ (funSpace V₂ V₃)) :=
  curry (curry g)
end Scott1980.Neighborhood.Exercise507


