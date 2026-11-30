-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise824.pairSpace_bot_fst
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:26:06.490144+00:00
-- url     : https://prove2.me/submissions/2c99dc7e-c82c-4fa9-8b10-8bbc304a3f87

import Definitions.hex_64.hex_c5.Def_Scott1980_Neighborhood_Exercise823
import Definitions.hex_94.hex_3a.Def_Scott1980_Neighborhood_Exercise824
import Theorems.hex_4c.hex_85.Thm_Scott1980_Neighborhood_Exercise824_pair_bot_bot

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Sub8_6 Exercise823
open Scott1980.Neighborhood.Exercise824
variable {α : Type} {E : NeighborhoodSystem α}
namespace Scott1980.Neighborhood.Exercise824
theorem _root_.solution : ((PairSpace (E := E)).bot).fst = (funSpace E E).bot := by
  rw [← pair_bot_bot, fst_pair]
end Scott1980.Neighborhood.Exercise824
