-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared33.left_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:08.693343+00:00
-- url     : https://prove2.me/submissions/24c06e34-2340-4eb3-ae63-ea686eb1f069

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_3f.hex_c7.Def_D1Bound5_SmallPairLightData33_Definitions_001
import Definitions.hex_d9.hex_c6.Def_D1Bound5_SmallPairLightData33_Definitions_002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared33.leftCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared33.sieve x.1)) = true := by
  first | rfl | decide
