-- Prove2me | solution 1 for Scott1980.Neighborhood.Subsystem.refl
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:54:08.787973+00:00
-- url     : https://prove2.me/submissions/be4dd2d0-28c0-42a5-a8f5-b9f3f0ec4fc9

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Definitions.hex_7b.hex_48.Def_Scott1980_Neighborhood_Definition610

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
variable {α : Type*}
open Scott1980.Neighborhood.Subsystem
namespace Scott1980.Neighborhood.Subsystem
theorem _root_.solution (D : NeighborhoodSystem α) : D ◁ D where
  master_eq := rfl
  sub h := h
  inter_closed _ _ h := h
end Scott1980.Neighborhood.Subsystem
