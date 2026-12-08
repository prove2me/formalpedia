-- Prove2me | solution 2 for Scott1980.Neighborhood.NeighborhoodSystem.mem_iUnion
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:46:21.957609+00:00
-- url     : https://prove2.me/submissions/1db26b94-adca-4f9e-a5ce-ca412a95e137

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Order.Monotone.Basic
import Definitions.hex_79.hex_e7.Def_Scott1980_Neighborhood_Theorem111
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)
theorem solution (x : ℕ → V.Element) (hmono : Monotone x) {X : Set α} :
    (V.iUnion x hmono).mem X ↔ ∃ n, (x n).mem X := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
