-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared43.left_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:44:23.8746+00:00
-- url     : https://prove2.me/submissions/25147b8b-10a0-459e-a235-8c9dff10645f

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_0b.hex_92.Def_D1Bound5_SmallPairLightData43Left_Definitions_001
import Definitions.hex_d8.hex_16.Def_D1Bound5_SmallPairLightData43Left_Definitions_002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared43.leftCached.map Prod.fst = PairLightPrepared43.leftVertices) = true := by
  first | rfl | decide
