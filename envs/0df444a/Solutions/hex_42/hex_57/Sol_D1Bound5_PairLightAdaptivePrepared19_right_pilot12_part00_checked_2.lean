-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared19.right_pilot12_part00_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:49:30.016127+00:00
-- url     : https://prove2.me/submissions/59d61654-bbc2-4704-a583-7d919bf5d6ec

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_c7.hex_7d.Def_D1Bound5_SmallPairLightData19RightCached_Definitions
import Definitions.hex_a6.hex_f1.Def_D1Bound5_SmallPairLightData19RightRows_Definitions
import Definitions.hex_75.hex_7b.Def_D1Bound5_SmallPairLightData19Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared19.sieve 12
      (PairLightPrepared19.rightCached.drop 0)
      (PairLightPrepared19.rightRows.drop 0) = true := by
  first | rfl | decide
