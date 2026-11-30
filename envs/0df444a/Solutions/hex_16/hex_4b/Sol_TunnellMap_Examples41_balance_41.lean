-- Prove2me | solution 1 for TunnellMap.Examples41.balance_41
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:32:55.763624+00:00
-- url     : https://prove2.me/submissions/4686e61c-e794-4343-a4ff-5998e327c2ff

import Definitions.hex_33.hex_c8.Def_TunnellMap_ComputableCounting
import Definitions.hex_a3.hex_a5.Def_TunnellMap_Examples41Deterministic
import Definitions.hex_da.hex_a8.Def_TunnellMap_N41Representations
import Theorems.hex_a4.hex_b4.Thm_TunnellMap_Examples41_card_BRep_41
import Theorems.hex_73.hex_b3.Thm_TunnellMap_Examples41_card_ARep_41

set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000
namespace TunnellMap.Examples41
theorem _root_.solution : Fintype.card (BRep 41) = 2 * Fintype.card (ARep 41) := by
  rw [card_BRep_41, card_ARep_41]
end TunnellMap.Examples41
