-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise713.InclStructure.toSystem_isEffectivelyGiven
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:59:24.553139+00:00
-- url     : https://prove2.me/submissions/4e47b78e-d208-4d0e-b3f6-9fcee33695e3

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_ab.hex_1b.Def_Scott1980_Neighborhood_Exercise713

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise713
open NeighborhoodSystem Domain.Recursive
open Scott1980.Neighborhood.Exercise713.InclStructure
variable (I : InclStructure)
namespace Scott1980.Neighborhood.Exercise713.InclStructure
theorem _root_.solution : I.toSystem.IsEffectivelyGiven := ⟨I.toPresentation⟩
end Scott1980.Neighborhood.Exercise713.InclStructure
