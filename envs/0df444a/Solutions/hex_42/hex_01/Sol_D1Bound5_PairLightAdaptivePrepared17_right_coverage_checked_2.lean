-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared17.right_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:44:25.287017+00:00
-- url     : https://prove2.me/submissions/9ce96d6f-282b-4bd7-9dca-efc1691a11a5

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_81.hex_4b.Def_D1Bound5_SmallPairLightData17_Definitions_004
import Definitions.hex_c0.hex_4f.Def_D1Bound5_SmallPairLightData17_Definitions_005
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared17.rightCached.map Prod.fst = PairLightPrepared17.rightVertices) = true := by
  first | rfl | decide
