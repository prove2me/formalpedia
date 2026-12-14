-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared4.right_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:07.545894+00:00
-- url     : https://prove2.me/submissions/41602786-700f-4d18-8907-c7cfb5525226

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_c9.hex_cf.Def_D1Bound5_SmallPairLightData4RightCached_Definitions
import Definitions.hex_ed.hex_39.Def_D1Bound5_SmallPairLightData4Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared4.rightCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared4.sieve x.1)) = true := by
  first | rfl | decide
