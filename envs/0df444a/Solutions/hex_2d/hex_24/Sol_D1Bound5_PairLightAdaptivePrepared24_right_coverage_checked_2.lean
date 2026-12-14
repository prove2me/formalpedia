-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared24.right_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:44:25.520518+00:00
-- url     : https://prove2.me/submissions/f6a39ec8-d7a2-4d79-a805-7adfd2245aad

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_55.hex_2d.Def_D1Bound5_SmallPairLightData24RightCached_Definitions
import Definitions.hex_ac.hex_65.Def_D1Bound5_SmallPairLightData24RightVertices_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared24.rightCached.map Prod.fst = PairLightPrepared24.rightVertices) = true := by
  first | rfl | decide
