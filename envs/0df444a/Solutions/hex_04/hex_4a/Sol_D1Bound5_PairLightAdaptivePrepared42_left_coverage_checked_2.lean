-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared42.left_coverage_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:44:23.917545+00:00
-- url     : https://prove2.me/submissions/420ba7af-6116-406b-9428-bb4bdd31538b

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_09.hex_f6.Def_D1Bound5_SmallPairLightData42_Definitions_001
import Definitions.hex_6c.hex_de.Def_D1Bound5_SmallPairLightData42_Definitions_002
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    decide (PairLightPrepared42.leftCached.map Prod.fst = PairLightPrepared42.leftVertices) = true := by
  first | rfl | decide
