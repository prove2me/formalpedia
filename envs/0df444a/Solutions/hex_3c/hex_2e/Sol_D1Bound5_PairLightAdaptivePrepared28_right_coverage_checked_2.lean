-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared28.right_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:44:25.287331+00:00
-- url     : https://prove2.me/submissions/eff55187-8049-4174-bb19-73d103bdcb24

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_ca.hex_5c.Def_D1Bound5_SmallPairLightData28RightCached_Definitions
import Definitions.hex_d7.hex_3b.Def_D1Bound5_SmallPairLightData28RightVertices_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared28.rightCached.map Prod.fst = PairLightPrepared28.rightVertices) = true := by
  first | rfl | decide
