-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared4.left_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:43:34.370319+00:00
-- url     : https://prove2.me/submissions/cb7a65e6-f34e-4c5d-beae-047727da0c4e

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_cf.hex_d8.Def_D1Bound5_SmallPairLightData4LeftCached_Definitions
import Definitions.hex_5c.hex_a6.Def_D1Bound5_SmallPairLightData4LeftVertices_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared4.leftCached.map Prod.fst = PairLightPrepared4.leftVertices) = true := by
  first | rfl | decide
