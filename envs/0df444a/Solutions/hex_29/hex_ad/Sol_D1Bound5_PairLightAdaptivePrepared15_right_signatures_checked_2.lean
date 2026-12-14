-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared15.right_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:09.762487+00:00
-- url     : https://prove2.me/submissions/61f79595-4cf4-477e-aa98-1236944a5805

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_ff.hex_be.Def_D1Bound5_SmallPairLightData15RightCached_Definitions
import Definitions.hex_bc.hex_30.Def_D1Bound5_SmallPairLightData15Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared15.rightCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared15.sieve x.1)) = true := by
  first | rfl | decide
