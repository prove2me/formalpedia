-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared25.right_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:09.983058+00:00
-- url     : https://prove2.me/submissions/a1c968c1-af17-480c-857b-13199110434e

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_34.hex_78.Def_D1Bound5_SmallPairLightData25Left_Definitions_001
import Definitions.hex_38.hex_90.Def_D1Bound5_SmallPairLightData25Right_Definitions_002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared25.rightCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared25.sieve x.1)) = true := by
  first | rfl | decide
