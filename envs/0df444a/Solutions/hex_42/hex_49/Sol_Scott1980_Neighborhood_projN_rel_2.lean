-- Prove2me | solution 2 for Scott1980.Neighborhood.projN_rel
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:26:49.84257+00:00
-- url     : https://prove2.me/submissions/6bcc344f-bdec-4be1-aa13-e3e8b7103d73

import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_9c.hex_19.Def_Scott1980_Neighborhood_Exercise316
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*}
variable (V : NeighborhoodSystem α)
variable {V}
open ApproximableMap
theorem solution {n : ℕ} {W : Set (ℕ × α)} {X : Set α} :
    (projN V n).rel W X ↔ (iterSys V).mem W ∧ V.mem X ∧ fiber W n ⊆ X := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
