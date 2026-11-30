-- Prove2me | solution 1 for Scott1980.Neighborhood.NeighborhoodSystem.le_iff_isOpen_imp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:58:36.534131+00:00
-- url     : https://prove2.me/submissions/ec07e4b7-3652-41e4-a786-e5f86c9d9573

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Topology.Inseparable
import Definitions.hex_16.hex_43.Def_Scott1980_Neighborhood_Exercise122
import Theorems.hex_b0.hex_62.Thm_Scott1980_Neighborhood_NeighborhoodSystem_isOpen_basicOpen
import Theorems.hex_ae.hex_22.Thm_Scott1980_Neighborhood_NeighborhoodSystem_isOpen_isUpperSet

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)
namespace Scott1980.Neighborhood.NeighborhoodSystem
theorem _root_.solution (x y : V.Element) :
    x ≤ y ↔ ∀ U : Set V.Element, IsOpen U → x ∈ U → y ∈ U := by
  constructor
  · intro hxy U hU hxU
    exact V.isOpen_isUpperSet hU hxU hxy
  · intro h
    exact fun X hX => h (V.basicOpen X) (V.isOpen_basicOpen X) hX
end Scott1980.Neighborhood.NeighborhoodSystem
