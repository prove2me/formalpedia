-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared43.left_prefix_001_part09_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:49:53.63843+00:00
-- url     : https://prove2.me/submissions/bab94e25-3348-47b2-b972-f11353098371

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_0b.hex_92.Def_D1Bound5_SmallPairLightData43Left_Definitions_001
import Definitions.hex_d8.hex_16.Def_D1Bound5_SmallPairLightData43Left_Definitions_002
import Definitions.hex_15.hex_e1.Def_D1Bound5_SmallPairLightData43Left_Definitions_003
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 1 3 PairLightPrepared43.sieve 12
      (PairLightPrepared43.leftCached.drop 199)
      (PairLightPrepared43.leftRows.drop 199) = true := by
  first | rfl | decide
