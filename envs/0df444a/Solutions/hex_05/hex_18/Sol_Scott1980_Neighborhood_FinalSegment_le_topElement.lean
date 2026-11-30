-- Prove2me | solution 1 for Scott1980.Neighborhood.FinalSegment.le_topElement
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:58:56.438941+00:00
-- url     : https://prove2.me/submissions/d2f50e63-7e51-468b-ba22-c1e208a3ec7a

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Order.UpperLower.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic
import Definitions.hex_fc.hex_6d.Def_Scott1980_Neighborhood_Exercise125

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.FinalSegment
open NeighborhoodSystem
variable {Δ : Type*} [LinearOrder Δ] [Nonempty Δ]
variable [WellFoundedLT Δ]
omit [WellFoundedLT Δ]
namespace Scott1980.Neighborhood.FinalSegment
theorem _root_.solution (x : (finalSegmentSystem Δ).Element) : x ≤ topElement :=
  fun _ hX => x.sub hX
end Scott1980.Neighborhood.FinalSegment
