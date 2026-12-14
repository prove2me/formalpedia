-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared2.left_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:06.627484+00:00
-- url     : https://prove2.me/submissions/7daff5e2-f90d-43ce-9fb5-281970ce9abe

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_81.hex_3c.Def_D1Bound5_SmallPairLightData2_Definitions_001
import Definitions.hex_b6.hex_1a.Def_D1Bound5_SmallPairLightData2_Definitions_002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared2.leftCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared2.sieve x.1)) = true := by
  first | rfl | decide
