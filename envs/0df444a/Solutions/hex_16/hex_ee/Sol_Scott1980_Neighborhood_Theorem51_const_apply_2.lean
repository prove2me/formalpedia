-- Prove2me | solution 2 for Scott1980.Neighborhood.Theorem51.const_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:36:08.971751+00:00
-- url     : https://prove2.me/submissions/ca51df49-1807-47f4-97f8-42874cd23c29

import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
import Definitions.hex_87.hex_3e.Def_Scott1980_Neighborhood_Theorem51

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ δ : Type*}
  {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}
  {V₃ : NeighborhoodSystem δ}
open Scott1980.Neighborhood.Theorem51
namespace Scott1980.Neighborhood.Theorem51
theorem _root_.solution (k : V₁.Element) (x : V₀.Element) :
    (constMap V₀ k).toElementMap x = k := toElementMap_constMap k x
end Scott1980.Neighborhood.Theorem51
