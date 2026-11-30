-- Prove2me | solution 1 for Scott1980.Neighborhood.principal_le_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:23:28.920147+00:00
-- url     : https://prove2.me/submissions/29f8d225-db99-443a-b917-fbac1d0ce8b2

import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {E : NeighborhoodSystem α}
variable {γ : Type u} {V : NeighborhoodSystem γ}
namespace Scott1980.Neighborhood
theorem _root_.solution {y : V.Element} {Z : Set γ} (hZ : y.mem Z) :
    V.principal (y.sub hZ) ≤ y :=
  fun _ ⟨hW, hZW⟩ => y.up_mem hZ hW hZW
end Scott1980.Neighborhood
