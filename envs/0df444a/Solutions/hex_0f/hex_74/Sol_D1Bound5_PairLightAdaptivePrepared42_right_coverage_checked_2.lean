-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared42.right_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:44:25.281367+00:00
-- url     : https://prove2.me/submissions/ca44e707-8eec-4293-b54f-eaca73da82e0

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_5f.hex_05.Def_D1Bound5_SmallPairLightData42_Definitions_003
import Definitions.hex_01.hex_d0.Def_D1Bound5_SmallPairLightData42_Definitions_004
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared42.rightCached.map Prod.fst = PairLightPrepared42.rightVertices) = true := by
  first | rfl | decide
