-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared46.left_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:43:34.673577+00:00
-- url     : https://prove2.me/submissions/b9b30fac-9b14-41fc-97ea-f90a9343c726

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_6d.hex_8f.Def_D1Bound5_SmallPairLightData46Left_Definitions_001
import Definitions.hex_be.hex_0a.Def_D1Bound5_SmallPairLightData46Left_Definitions_002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared46.leftCached.map Prod.fst = PairLightPrepared46.leftVertices) = true := by
  first | rfl | decide
