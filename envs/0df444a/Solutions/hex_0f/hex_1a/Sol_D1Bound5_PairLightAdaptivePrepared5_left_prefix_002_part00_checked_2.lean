-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared5.left_prefix_002_part00_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:49:23.155132+00:00
-- url     : https://prove2.me/submissions/d3aeab45-546c-4b8e-a4fc-80f79542e5ab

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_90.hex_c6.Def_D1Bound5_SmallPairLightData5LeftCached_Definitions
import Definitions.hex_93.hex_95.Def_D1Bound5_SmallPairLightData5LeftRows_Definitions
import Definitions.hex_3e.hex_c5.Def_D1Bound5_SmallPairLightData5Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared5.sieve 24
      (PairLightPrepared5.leftCached.drop 269)
      (PairLightPrepared5.leftRows.drop 269) = true := by
  first | rfl | decide
