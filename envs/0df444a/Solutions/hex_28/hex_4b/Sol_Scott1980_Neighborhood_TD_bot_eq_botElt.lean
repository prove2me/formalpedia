-- Prove2me | solution 1 for Scott1980.Neighborhood.TD_bot_eq_botElt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:01:25.121312+00:00
-- url     : https://prove2.me/submissions/9cfb3971-3a24-4a4d-be7e-d855aebd3405

import Definitions.hex_db.hex_fe.Def_Scott1980_Neighborhood_Exercise817
import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Definitions.hex_2c.hex_60.Def_Scott1980_Neighborhood_Exercise326Sum
import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_93.hex_b7.Def_Scott1980_Neighborhood_Exercise819

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Exercise326
universe u
variable {α β γ δ : Type*}
namespace Scott1980.Neighborhood
theorem _root_.solution : TD.bot = Example23.botElt :=
  le_antisymm (NeighborhoodSystem.bot_le _ _) (Example23.botElt_le _)
end Scott1980.Neighborhood
