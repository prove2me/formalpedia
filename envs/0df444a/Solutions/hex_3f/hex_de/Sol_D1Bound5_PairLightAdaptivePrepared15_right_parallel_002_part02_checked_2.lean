-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared15.right_parallel_002_part02_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:49:07.986763+00:00
-- url     : https://prove2.me/submissions/45efa0e2-2b04-4ca9-b030-bd8346dae2a3

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_ff.hex_be.Def_D1Bound5_SmallPairLightData15RightCached_Definitions
import Definitions.hex_62.hex_b6.Def_D1Bound5_SmallPairLightData15RightRows_Definitions
import Definitions.hex_bc.hex_30.Def_D1Bound5_SmallPairLightData15Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 0 2 PairLightPrepared15.sieve 12
      (PairLightPrepared15.rightCached.drop 238) (PairLightPrepared15.rightRows.drop 238) = true := by
  first | rfl | decide
