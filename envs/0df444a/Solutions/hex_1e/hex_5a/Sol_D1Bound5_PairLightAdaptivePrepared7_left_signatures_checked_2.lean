-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared7.left_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:06.586731+00:00
-- url     : https://prove2.me/submissions/e202faa5-73c9-457e-bc13-ec0cea2715d1

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_03.hex_6a.Def_D1Bound5_SmallPairLightData7LeftCached_Definitions
import Definitions.hex_8c.hex_da.Def_D1Bound5_SmallPairLightData7Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared7.leftCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared7.sieve x.1)) = true := by
  first | rfl | decide
