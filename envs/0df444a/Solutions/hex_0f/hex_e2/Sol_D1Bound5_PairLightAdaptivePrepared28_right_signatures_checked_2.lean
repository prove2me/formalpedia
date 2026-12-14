-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared28.right_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:13.982143+00:00
-- url     : https://prove2.me/submissions/2d98a799-40c5-4c8d-9241-da6499dbd2fe

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_ca.hex_5c.Def_D1Bound5_SmallPairLightData28RightCached_Definitions
import Definitions.hex_24.hex_69.Def_D1Bound5_SmallPairLightData28Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared28.rightCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared28.sieve x.1)) = true := by
  first | rfl | decide
