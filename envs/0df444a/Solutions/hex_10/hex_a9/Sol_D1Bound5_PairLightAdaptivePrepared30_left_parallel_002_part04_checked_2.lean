-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared30.left_parallel_002_part04_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:42.591258+00:00
-- url     : https://prove2.me/submissions/662f9536-b7be-4336-b3b9-4f689bcc20f3

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_d1.hex_2f.Def_D1Bound5_SmallPairLightData30LeftCached_Definitions
import Definitions.hex_ce.hex_e6.Def_D1Bound5_SmallPairLightData30LeftRows_Definitions
import Definitions.hex_8a.hex_b6.Def_D1Bound5_SmallPairLightData30Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared30.sieve 12
      (PairLightPrepared30.leftCached.drop 260) (PairLightPrepared30.leftRows.drop 260) = true := by
  first | rfl | decide
