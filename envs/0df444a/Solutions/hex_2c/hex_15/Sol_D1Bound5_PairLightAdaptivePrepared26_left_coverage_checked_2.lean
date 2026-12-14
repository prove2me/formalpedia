-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared26.left_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:44:23.834489+00:00
-- url     : https://prove2.me/submissions/42e73797-cd03-4437-9603-02a104dce7bc

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_7e.hex_85.Def_D1Bound5_SmallPairLightData26_Definitions_003
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared26.leftCached.map Prod.fst = PairLightPrepared26.leftVertices) = true := by
  first | rfl | decide
