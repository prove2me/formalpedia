-- Prove2me | solution 2 for Scott1980.Neighborhood.FinalSegment.eq_topElement_of_isTotal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:24:40.98277+00:00
-- url     : https://prove2.me/submissions/db777424-2751-4b28-bcc0-7285ad4f4d81

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Order.UpperLower.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic
import Definitions.hex_fc.hex_6d.Def_Scott1980_Neighborhood_Exercise125
import Theorems.hex_05.hex_18.Thm_Scott1980_Neighborhood_FinalSegment_le_topElement

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.FinalSegment
open NeighborhoodSystem
variable {Δ : Type*} [LinearOrder Δ] [Nonempty Δ]
variable [WellFoundedLT Δ]
omit [WellFoundedLT Δ]
namespace Scott1980.Neighborhood.FinalSegment
theorem _root_.solution {x : (finalSegmentSystem Δ).Element}
    (hx : (finalSegmentSystem Δ).IsTotal x) : x = topElement :=
  le_antisymm (le_topElement x) (hx topElement (le_topElement x))
end Scott1980.Neighborhood.FinalSegment
