-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise507.uncurry_lam_two_vars
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:39:28.047621+00:00
-- url     : https://prove2.me/submissions/8dd01383-15b8-4122-b8b6-c5f8969001e2

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_97.hex_18.Def_Scott1980_Neighborhood_Exercise507

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise507
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
variable {α β γ δ : Type*}
  {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
  {V₂ : NeighborhoodSystem γ} {V₃ : NeighborhoodSystem δ}
namespace Scott1980.Neighborhood.Exercise507
theorem _root_.solution (g : ApproximableMap (prod V₀ V₁) V₂) : uncurry (curry g) = g :=
  uncurry_curry g
end Scott1980.Neighborhood.Exercise507
