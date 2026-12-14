-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared3.right_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:44:23.886757+00:00
-- url     : https://prove2.me/submissions/04876e77-3bc7-4d92-948c-f7327efde140

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_3a.hex_2f.Def_D1Bound5_SmallPairLightData3RightCached_Definitions
import Definitions.hex_ea.hex_5c.Def_D1Bound5_SmallPairLightData3RightVertices_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared3.rightCached.map Prod.fst = PairLightPrepared3.rightVertices) = true := by
  first | rfl | decide
