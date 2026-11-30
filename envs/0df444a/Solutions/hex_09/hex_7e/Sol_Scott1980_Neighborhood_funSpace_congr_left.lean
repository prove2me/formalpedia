-- Prove2me | solution 1 for Scott1980.Neighborhood.funSpace_congr_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:12:32.239115+00:00
-- url     : https://prove2.me/submissions/c62266a5-a4be-4069-8038-aa2af049bee9

import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Definitions.hex_ca.hex_8b.Def_Scott1980_Neighborhood_Exercise324
import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
import Definitions.hex_b8.hex_86.Def_Scott1980_Neighborhood_Exercise825Congr
import Theorems.hex_f7.hex_46.Thm_Scott1980_Neighborhood_funSpace_congr
import Theorems.hex_dd.hex_15.Thm_Scott1980_Neighborhood_Isomorphic_refl
import Theorems.hex_2e.hex_a8.Thm_Scott1980_Neighborhood_Subsystem_refl


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ α' β' : Type*}
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable {V₀' : NeighborhoodSystem α'} {V₁' : NeighborhoodSystem β'}
namespace Scott1980.Neighborhood
theorem _root_.solution (h0 : V₀ ≅ᴰ V₀') : funSpace V₀ V₁ ≅ᴰ funSpace V₀' V₁ :=
  funSpace_congr h0 (Isomorphic.refl V₁)
end Scott1980.Neighborhood
