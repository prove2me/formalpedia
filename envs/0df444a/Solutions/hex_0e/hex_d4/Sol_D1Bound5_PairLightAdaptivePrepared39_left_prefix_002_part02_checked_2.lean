-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared39.left_prefix_002_part02_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:49:53.337372+00:00
-- url     : https://prove2.me/submissions/3333ce3d-9a4d-49e2-ae49-b7fe2f66e70d

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_73.hex_d5.Def_D1Bound5_SmallPairLightData39LeftCached_Definitions
import Definitions.hex_00.hex_5a.Def_D1Bound5_SmallPairLightData39LeftRows_Definitions
import Definitions.hex_3d.hex_0b.Def_D1Bound5_SmallPairLightData39Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 1 2 PairLightPrepared39.sieve 24
      (PairLightPrepared39.leftCached.drop 281)
      (PairLightPrepared39.leftRows.drop 281) = true := by
  first | rfl | decide
