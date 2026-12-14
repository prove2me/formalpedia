-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared5.right_prefix_001_part03_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:49:31.62552+00:00
-- url     : https://prove2.me/submissions/f94aec71-a3d1-4046-bf34-8b519ccadd69

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_7e.hex_ff.Def_D1Bound5_SmallPairLightData5RightCached_Definitions
import Definitions.hex_6b.hex_24.Def_D1Bound5_SmallPairLightData5RightRows_Definitions
import Definitions.hex_3e.hex_c5.Def_D1Bound5_SmallPairLightData5Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared5.sieve 24
      (PairLightPrepared5.rightCached.drop 178)
      (PairLightPrepared5.rightRows.drop 178) = true := by
  first | rfl | decide
