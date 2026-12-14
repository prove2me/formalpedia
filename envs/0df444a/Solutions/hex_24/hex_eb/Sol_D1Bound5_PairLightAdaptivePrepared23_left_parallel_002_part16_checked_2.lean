-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared23.left_parallel_002_part16_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:48:01.277489+00:00
-- url     : https://prove2.me/submissions/af7522e9-6e2b-4017-a27e-c338babfb2d9

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_b8.hex_c2.Def_D1Bound5_SmallPairLightData23LeftCached_Definitions
import Definitions.hex_34.hex_c7.Def_D1Bound5_SmallPairLightData23LeftRows_Definitions
import Definitions.hex_71.hex_00.Def_D1Bound5_SmallPairLightData23Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared23.sieve 12
      (PairLightPrepared23.leftCached.drop 404) (PairLightPrepared23.leftRows.drop 404) = true := by
  first | rfl | decide
