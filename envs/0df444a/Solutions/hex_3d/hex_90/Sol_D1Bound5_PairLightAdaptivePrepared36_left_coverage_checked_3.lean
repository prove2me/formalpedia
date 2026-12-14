-- Prove2me | solution 3 for D1Bound5.PairLightAdaptivePrepared36.left_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:43:37.392432+00:00
-- url     : https://prove2.me/submissions/bf3a1385-2152-4f94-87a7-b322a940e6f2

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_7b.hex_61.Def_D1Bound5_SmallPairLightData36LeftCached_Definitions
import Definitions.hex_22.hex_f4.Def_D1Bound5_SmallPairLightData36LeftVertices_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared36.leftCached.map Prod.fst = PairLightPrepared36.leftVertices) = true := by
  first | rfl | decide
