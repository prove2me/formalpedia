-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared29.left_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:08.725509+00:00
-- url     : https://prove2.me/submissions/78cd000c-fc93-44c2-be5a-5309beb9f54f

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_60.hex_45.Def_D1Bound5_SmallPairLightData29Left_Definitions_001
import Definitions.hex_42.hex_f3.Def_D1Bound5_SmallPairLightData29Left_Definitions_002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared29.leftCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared29.sieve x.1)) = true := by
  first | rfl | decide
