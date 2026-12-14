-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared21.right_parallel_000_part03_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:55.688684+00:00
-- url     : https://prove2.me/submissions/1d1757f4-be3a-4f8a-978c-857ab4b358f1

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
      (PairLightPrepared21.rightCached.drop 36) (PairLightPrepared21.rightRows.drop 36) = true := by
  first | rfl | decide
