-- Prove2me | solution 2 for Scott1980.Neighborhood.exercise813a
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:04:01.020144+00:00
-- url     : https://prove2.me/submissions/5f485c7e-36fd-4ec7-a059-b13701a5068a

import Definitions.hex_a1.hex_53.Def_Scott1980_Neighborhood_Exercise812
import Definitions.hex_24.hex_ef.Def_Scott1980_Neighborhood_Exercise812g4
import Definitions.hex_3e.hex_30.Def_Scott1980_Neighborhood_Exercise813a

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
namespace Scott1980.Neighborhood
theorem _root_.solution : U ≅ᴰ V := ⟨effectiveIso812_UV.toDomainIso⟩
end Scott1980.Neighborhood
