-- Prove2me | solution 1 for TunnellMap.Examples41.bTriples_41_split
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:16:11.527531+00:00
-- url     : https://prove2.me/submissions/8d2d7d9a-5d19-4e69-a186-8659b6888e1a

import Definitions.hex_33.hex_c8.Def_TunnellMap_ComputableCounting
import Definitions.hex_a3.hex_a5.Def_TunnellMap_Examples41Deterministic
import Definitions.hex_da.hex_a8.Def_TunnellMap_N41Representations
import Theorems.hex_a4.hex_b4.Thm_TunnellMap_Examples41_card_BRep_41

set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000
namespace TunnellMap.Examples41
theorem _root_.solution :
    (bEvenTriples 41).length + (bDirectTriples 41).length +
      (bResidualTriples 41).length = Fintype.card (BRep 41) := by
  rw [card_BRep_41]
  decide +kernel
end TunnellMap.Examples41
