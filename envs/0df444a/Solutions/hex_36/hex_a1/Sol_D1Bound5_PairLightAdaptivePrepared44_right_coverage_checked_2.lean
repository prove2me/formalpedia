-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared44.right_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:44:25.1696+00:00
-- url     : https://prove2.me/submissions/21d7bf57-89a9-440d-aa82-bb5c6c23a917

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_67.hex_86.Def_D1Bound5_SmallPairLightData44_Definitions_003
import Definitions.hex_be.hex_65.Def_D1Bound5_SmallPairLightData44_Definitions_004
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared44.rightCached.map Prod.fst = PairLightPrepared44.rightVertices) = true := by
  first | rfl | decide
