-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared18.right_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:09.680003+00:00
-- url     : https://prove2.me/submissions/0cb16b19-9b12-40ff-974a-be5bb85c5890

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_f0.hex_44.Def_D1Bound5_SmallPairLightData18_Definitions_001
import Definitions.hex_a8.hex_ad.Def_D1Bound5_SmallPairLightData18_Definitions_004
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared18.rightCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared18.sieve x.1)) = true := by
  first | rfl | decide
