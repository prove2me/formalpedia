-- Prove2me | solution 2 for Scott1980.Neighborhood.unitSys_isEffectivelyGiven
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:54:15.375241+00:00
-- url     : https://prove2.me/submissions/2b11861a-1f6d-4e10-a759-1be9f73b4d70

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*}
namespace Scott1980.Neighborhood
theorem _root_.solution : unitSys.IsEffectivelyGiven :=
  ⟨unitPresentation⟩
end Scott1980.Neighborhood
