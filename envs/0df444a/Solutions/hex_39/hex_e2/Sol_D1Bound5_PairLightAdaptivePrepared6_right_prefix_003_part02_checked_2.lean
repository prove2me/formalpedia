-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared6.right_prefix_003_part02_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:49:30.778307+00:00
-- url     : https://prove2.me/submissions/d0df73ba-adbc-4ee5-a564-6cd651206c89

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_46.hex_ae.Def_D1Bound5_SmallPairLightData6RightCached_Definitions
import Definitions.hex_0b.hex_ce.Def_D1Bound5_SmallPairLightData6RightRows_Definitions
import Definitions.hex_b1.hex_aa.Def_D1Bound5_SmallPairLightData6Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared6.sieve 17
      (PairLightPrepared6.rightCached.drop 249)
      (PairLightPrepared6.rightRows.drop 249) = true := by
  first | rfl | decide
