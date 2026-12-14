-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared4.left_prefix_004_part02_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:49:22.872793+00:00
-- url     : https://prove2.me/submissions/fc0178fe-0f18-456c-8bc2-12914b356b76

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_cf.hex_d8.Def_D1Bound5_SmallPairLightData4LeftCached_Definitions
import Definitions.hex_99.hex_ed.Def_D1Bound5_SmallPairLightData4LeftRows_Definitions
import Definitions.hex_ed.hex_39.Def_D1Bound5_SmallPairLightData4Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared4.sieve 64
      (PairLightPrepared4.leftCached.drop 486)
      (PairLightPrepared4.leftRows.drop 486) = true := by
  first | rfl | decide
