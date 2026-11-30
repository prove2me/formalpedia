-- Prove2me | solution 2 for Scott1980.Neighborhood.principal_isCompactElt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:38:01.048586+00:00
-- url     : https://prove2.me/submissions/543ccc4c-9036-47e8-af87-55f42d90246c

import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
import Theorems.hex_55.hex_75.Thm_Scott1980_Neighborhood_principal_compact

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {E : NeighborhoodSystem α}
variable {γ : Type u} {V : NeighborhoodSystem γ}
namespace Scott1980.Neighborhood
theorem _root_.solution {X : Set γ} (hX : V.mem X) : IsCompactElt (V.principal hX) :=
  fun d hdir h => principal_compact hX d hdir h
end Scott1980.Neighborhood
