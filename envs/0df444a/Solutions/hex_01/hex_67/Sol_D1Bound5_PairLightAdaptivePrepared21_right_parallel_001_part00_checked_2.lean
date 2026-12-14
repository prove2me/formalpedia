-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared21.right_parallel_001_part00_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:55.566835+00:00
-- url     : https://prove2.me/submissions/3c55c2f6-cc8d-4a50-8d37-3e29c2eb617f

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_3d.hex_c3.Def_D1Bound5_SmallPairLightData21RightCached_Definitions
import Definitions.hex_89.hex_07.Def_D1Bound5_SmallPairLightData21RightRows_Definitions
import Definitions.hex_27.hex_a5.Def_D1Bound5_SmallPairLightData21Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared21.sieve 12
      (PairLightPrepared21.rightCached.drop 82) (PairLightPrepared21.rightRows.drop 82) = true := by
  first | rfl | decide
