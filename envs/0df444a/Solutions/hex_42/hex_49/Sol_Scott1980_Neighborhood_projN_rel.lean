-- Prove2me | solution 1 for Scott1980.Neighborhood.projN_rel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:09:42.860231+00:00
-- url     : https://prove2.me/submissions/56f901c5-0ec0-47ce-ae71-be1d68895841

import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_9c.hex_19.Def_Scott1980_Neighborhood_Exercise316

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*}
variable (V : NeighborhoodSystem α)
variable {V}
open ApproximableMap
namespace Scott1980.Neighborhood
theorem _root_.solution {n : ℕ} {W : Set (ℕ × α)} {X : Set α} :
    (projN V n).rel W X ↔ (iterSys V).mem W ∧ V.mem X ∧ fiber W n ⊆ X := Iff.rfl
end Scott1980.Neighborhood
