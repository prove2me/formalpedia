-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared21.left_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:44:23.41232+00:00
-- url     : https://prove2.me/submissions/3fe9117c-2678-4442-b620-aab805737e2c

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_0f.hex_83.Def_D1Bound5_SmallPairLightData21LeftCached_Definitions
import Definitions.hex_24.hex_5d.Def_D1Bound5_SmallPairLightData21LeftVertices_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared21.leftCached.map Prod.fst = PairLightPrepared21.leftVertices) = true := by
  first | rfl | decide
