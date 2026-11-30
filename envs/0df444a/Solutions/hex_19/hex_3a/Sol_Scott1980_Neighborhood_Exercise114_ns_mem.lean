-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise114.ns_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:36:55.51271+00:00
-- url     : https://prove2.me/submissions/9ed5422b-0f37-4c6b-8b23-421202813d19

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic
import Definitions.hex_8b.hex_09.Def_Scott1980_Neighborhood_Exercise114

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise114
open Scott1980.Neighborhood NeighborhoodSystem
namespace Scott1980.Neighborhood.Exercise114
theorem _root_.solution {X : Set ℕ} : neighborhoodSystem.mem X ↔ mem X := Iff.rfl
end Scott1980.Neighborhood.Exercise114
