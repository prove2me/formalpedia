-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared14.left_parallel_001_part08_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:36.163933+00:00
-- url     : https://prove2.me/submissions/f6dd29e6-e130-43bf-b9c8-7f6be59b1073

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_01.hex_f0.Def_D1Bound5_SmallPairLightData14LeftCached_Definitions
import Definitions.hex_54.hex_30.Def_D1Bound5_SmallPairLightData14LeftRows_Definitions
import Definitions.hex_01.hex_a6.Def_D1Bound5_SmallPairLightData14Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 0 2 PairLightPrepared14.sieve 12
      (PairLightPrepared14.leftCached.drop 184) (PairLightPrepared14.leftRows.drop 184) = true := by
  first | rfl | decide
