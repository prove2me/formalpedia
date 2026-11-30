-- Prove2me | solution 1 for Scott1980.Neighborhood.example84a
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:08:47.539007+00:00
-- url     : https://prove2.me/submissions/b99d7eb0-47d1-42ab-a709-c17e65fc33cc

import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_f1.hex_29.Def_Scott1980_Neighborhood_Example84
import Theorems.hex_18.hex_b2.Thm_Scott1980_Neighborhood_isRetraction_a

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap ApproximableMap₂
variable {α : Type*} {D : NeighborhoodSystem α}
variable (u : D.Element) (hu : u ≠ D.bot)
namespace Scott1980.Neighborhood
theorem _root_.solution (hu : u ≠ D.bot) :
    IsRetraction (a u) ∧ Nonempty (O.Element ≃o {y : D.Element // (a u).toElementMap y = y}) :=
  ⟨isRetraction_a u hu, ⟨fixIso u hu⟩⟩
end Scott1980.Neighborhood
