-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared33.right_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:14.016411+00:00
-- url     : https://prove2.me/submissions/c9275f31-5edb-4d27-be96-85d23001953f

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_3f.hex_c7.Def_D1Bound5_SmallPairLightData33_Definitions_001
import Definitions.hex_82.hex_15.Def_D1Bound5_SmallPairLightData33_Definitions_005
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared33.rightCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared33.sieve x.1)) = true := by
  first | rfl | decide
