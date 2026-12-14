-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared8.right_prefix_005_part04_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:49:32.366288+00:00
-- url     : https://prove2.me/submissions/efb45981-bef2-48d4-8c4a-0a8175e94f38

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_0d.hex_69.Def_D1Bound5_SmallPairLightData8RightCached_Definitions
import Definitions.hex_28.hex_4c.Def_D1Bound5_SmallPairLightData8RightRows_Definitions
import Definitions.hex_b1.hex_34.Def_D1Bound5_SmallPairLightData8Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared8.sieve 27
      (PairLightPrepared8.rightCached.drop 464)
      (PairLightPrepared8.rightRows.drop 464) = true := by
  first | rfl | decide
