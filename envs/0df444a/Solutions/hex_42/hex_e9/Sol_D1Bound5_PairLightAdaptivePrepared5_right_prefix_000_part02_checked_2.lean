-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared5.right_prefix_000_part02_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:49:24.803131+00:00
-- url     : https://prove2.me/submissions/06cfa51f-68a6-4e59-b918-9a3711025756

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
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared5.sieve 12
      (PairLightPrepared5.rightCached.drop 24)
      (PairLightPrepared5.rightRows.drop 24) = true := by
  first | rfl | decide
