-- Prove2me | solution 1 for Scott1980.Neighborhood.Example12.neighborhoodSystem.bot_is_unique_partial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:34:34.695122+00:00
-- url     : https://prove2.me/submissions/c152526a-4044-44f3-aad1-da2ad846cba7

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_ee.hex_59.Def_Scott1980_Neighborhood_Example12
import Theorems.hex_9b.hex_0e.Thm_Scott1980_Neighborhood_Example12_neighborhoodSystem_element_classification

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example12
open Scott1980.Neighborhood.Example12.neighborhoodSystem
open NeighborhoodSystem
namespace Scott1980.Neighborhood.Example12.neighborhoodSystem
theorem _root_.solution (x : neighborhoodSystem.Element) :
    x ≠ elemZero → x ≠ elemOne → x = bot := by
  intro hne0 hne1
  rcases element_classification x with hx | hx | hx
  · exact hx
  · exact (hne0 hx).elim
  · exact (hne1 hx).elim
end Scott1980.Neighborhood.Example12.neighborhoodSystem
