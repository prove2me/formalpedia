-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared35.right_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:44:25.041736+00:00
-- url     : https://prove2.me/submissions/0a91f068-f08c-4e31-a5fc-e0c05c3f9531

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_e1.hex_3e.Def_D1Bound5_SmallPairLightData35Right_Definitions_001
import Definitions.hex_e3.hex_c8.Def_D1Bound5_SmallPairLightData35Right_Definitions_002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared35.rightCached.map Prod.fst = PairLightPrepared35.rightVertices) = true := by
  first | rfl | decide
