-- Prove2me | solution 2 for Scott1980.Neighborhood.NeighborhoodSystem.mem_principal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:36:34.831428+00:00
-- url     : https://prove2.me/submissions/63ba1fc5-59ac-4ff1-a852-7671771c451b

import Mathlib.Data.Set.Basic
import Mathlib.Order.Hom.Basic
import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)
theorem solution {X Y : Set α} (hX : V.mem X) :
    (V.principal hX).mem Y ↔ V.mem Y ∧ X ⊆ Y := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
