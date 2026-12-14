-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared30.right_parallel_002_part05_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:49:05.514757+00:00
-- url     : https://prove2.me/submissions/bea0537d-3e5a-4eb1-9775-ce21ffc6abf1

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_a2.hex_80.Def_D1Bound5_SmallPairLightData30RightCached_Definitions
import Definitions.hex_55.hex_47.Def_D1Bound5_SmallPairLightData30RightRows_Definitions
import Definitions.hex_8a.hex_b6.Def_D1Bound5_SmallPairLightData30Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared30.sieve 12
      (PairLightPrepared30.rightCached.drop 274) (PairLightPrepared30.rightRows.drop 274) = true := by
  first | rfl | decide
