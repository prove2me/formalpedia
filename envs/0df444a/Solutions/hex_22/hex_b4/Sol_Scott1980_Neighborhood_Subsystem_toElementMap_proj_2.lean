-- Prove2me | solution 2 for Scott1980.Neighborhood.Subsystem.toElementMap_proj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:42:59.217389+00:00
-- url     : https://prove2.me/submissions/46ce7a28-3bfb-4c50-88d5-f0ca1465e5a3

import Definitions.hex_7b.hex_48.Def_Scott1980_Neighborhood_Definition610
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_82.hex_d6.Def_Scott1980_Neighborhood_Proposition612

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*}
open Scott1980.Neighborhood.Subsystem
variable {D E : NeighborhoodSystem α}
namespace Scott1980.Neighborhood.Subsystem
theorem _root_.solution (h : D ◁ E) (y : E.Element) {X : Set α} :
    (h.proj.toElementMap y).mem X ↔ y.mem X ∧ D.mem X := by
  constructor
  · rintro ⟨Y, hY, hEY, hX, hYX⟩
    exact ⟨y.up_mem hY (h.sub hX) hYX, hX⟩
  · rintro ⟨hX, hDX⟩
    exact ⟨X, hX, y.sub hX, hDX, subset_rfl⟩
end Scott1980.Neighborhood.Subsystem
