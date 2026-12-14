-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared11.right_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:44:24.96427+00:00
-- url     : https://prove2.me/submissions/b06b5e3c-b576-4b75-a81b-e1924e6c1fbf

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_9b.hex_c8.Def_D1Bound5_SmallPairLightData11Right_Definitions_001
import Definitions.hex_2e.hex_41.Def_D1Bound5_SmallPairLightData11Right_Definitions_002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared11.rightCached.map Prod.fst = PairLightPrepared11.rightVertices) = true := by
  first | rfl | decide
