-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared36.left_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:37:59.845477+00:00
-- url     : https://prove2.me/submissions/da17157c-d95d-4b3b-b67f-4d11efac589b

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_7b.hex_61.Def_D1Bound5_SmallPairLightData36LeftCached_Definitions
import Definitions.hex_22.hex_f4.Def_D1Bound5_SmallPairLightData36LeftVertices_Definitions
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared36.leftCached.map Prod.fst = PairLightPrepared36.leftVertices) = true := by
  first | rfl | decide
