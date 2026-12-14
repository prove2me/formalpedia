-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared7.right_prefix_001_part02_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:49:31.382615+00:00
-- url     : https://prove2.me/submissions/f8fdae34-5070-4e33-a99e-62ce7c120f8d

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_fd.hex_78.Def_D1Bound5_SmallPairLightData7RightCached_Definitions
import Definitions.hex_d2.hex_2b.Def_D1Bound5_SmallPairLightData7RightRows_Definitions
import Definitions.hex_8c.hex_da.Def_D1Bound5_SmallPairLightData7Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared7.sieve 24
      (PairLightPrepared7.rightCached.drop 154)
      (PairLightPrepared7.rightRows.drop 154) = true := by
  first | rfl | decide
