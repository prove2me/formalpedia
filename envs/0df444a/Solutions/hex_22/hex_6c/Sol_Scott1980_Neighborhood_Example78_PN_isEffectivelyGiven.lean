-- Prove2me | solution 1 for Scott1980.Neighborhood.Example78.PN_isEffectivelyGiven
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:57:04.29513+00:00
-- url     : https://prove2.me/submissions/42dc887c-25bc-408d-adb7-3a8871050168

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_b5.hex_0c.Def_Scott1980_Neighborhood_Example78

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example78
open Domain.Recursive NeighborhoodSystem
namespace Scott1980.Neighborhood.Example78
theorem _root_.solution : PN.IsEffectivelyGiven := ⟨PNpres⟩
end Scott1980.Neighborhood.Example78
