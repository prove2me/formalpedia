-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared35.left_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:08.184618+00:00
-- url     : https://prove2.me/submissions/4439e8f5-b5f3-4678-bed0-47d4201e9256

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_7f.hex_30.Def_D1Bound5_SmallPairLightData35Left_Definitions_001
import Definitions.hex_d5.hex_82.Def_D1Bound5_SmallPairLightData35Left_Definitions_002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared35.leftCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared35.sieve x.1)) = true := by
  first | rfl | decide
