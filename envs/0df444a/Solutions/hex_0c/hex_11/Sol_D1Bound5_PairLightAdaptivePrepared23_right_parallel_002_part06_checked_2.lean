-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared23.right_parallel_002_part06_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:49:07.628269+00:00
-- url     : https://prove2.me/submissions/264cc472-6d8d-4467-9af6-8fe6f5f42c3b

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_25.hex_b1.Def_D1Bound5_SmallPairLightData23RightCached_Definitions
import Definitions.hex_bf.hex_e8.Def_D1Bound5_SmallPairLightData23RightRows_Definitions
import Definitions.hex_71.hex_00.Def_D1Bound5_SmallPairLightData23Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared23.sieve 12
      (PairLightPrepared23.rightCached.drop 286) (PairLightPrepared23.rightRows.drop 286) = true := by
  first | rfl | decide
