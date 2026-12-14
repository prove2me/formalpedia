-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared3.right_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:07.696588+00:00
-- url     : https://prove2.me/submissions/bda9948d-5638-4579-babc-3f0d36fb8d83

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_48.hex_99.Def_D1Bound5_SmallPairLightData3Left_Definitions_001
import Definitions.hex_3a.hex_2f.Def_D1Bound5_SmallPairLightData3RightCached_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared3.rightCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared3.sieve x.1)) = true := by
  first | rfl | decide
