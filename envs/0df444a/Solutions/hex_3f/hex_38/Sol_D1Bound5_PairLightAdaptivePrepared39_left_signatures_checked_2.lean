-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared39.left_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:08.221337+00:00
-- url     : https://prove2.me/submissions/8288cde7-0256-4cc2-a9cd-48dd7be8801a

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_73.hex_d5.Def_D1Bound5_SmallPairLightData39LeftCached_Definitions
import Definitions.hex_3d.hex_0b.Def_D1Bound5_SmallPairLightData39Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared39.leftCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared39.sieve x.1)) = true := by
  first | rfl | decide
