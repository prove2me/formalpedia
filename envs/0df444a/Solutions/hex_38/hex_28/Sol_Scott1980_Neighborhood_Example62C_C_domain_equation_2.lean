-- Prove2me | solution 2 for Scott1980.Neighborhood.Example62C.C_domain_equation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:42:29.015054+00:00
-- url     : https://prove2.me/submissions/bcf53368-12ac-4995-990d-b995697e5df1

import Definitions.hex_ea.hex_3f.Def_Scott1980_Neighborhood_Example62
import Definitions.hex_75.hex_80.Def_Scott1980_Neighborhood_Example44
import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_e4.hex_36.Def_Scott1980_Neighborhood_Example62C

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap ExampleB Example44 Example62
variable {α β γ : Type*}
variable (V₀ : NeighborhoodSystem α) (V₁ : NeighborhoodSystem β) (V₂ : NeighborhoodSystem γ)
variable {V₀ V₁ V₂}
open Scott1980.Neighborhood.Example62C
namespace Scott1980.Neighborhood.Example62C
theorem _root_.solution :
    C ≅ᴰ sum3 unitSys C C unitSys_nonempty C_nonempty C_nonempty :=
  ⟨ccEquiv⟩
end Scott1980.Neighborhood.Example62C
