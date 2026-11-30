-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise724.LenumSubsetChar_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:35:28.83586+00:00
-- url     : https://prove2.me/submissions/f33a7df7-eb76-4c95-8b28-6c321ead9790

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_17.hex_06.Def_Scott1980_Neighborhood_Exercise724

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise724
open NeighborhoodSystem Domain.Recursive
namespace Scott1980.Neighborhood.Exercise724
theorem _root_.solution (t : ℕ) : LenumSubsetChar t ≤ 1 :=
  isPrefixChar_le_one _ _
end Scott1980.Neighborhood.Exercise724
