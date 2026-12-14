-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared7.left_prefix_002_part05_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:49:22.713427+00:00
-- url     : https://prove2.me/submissions/96030bfe-4b9f-4620-9961-5202a4339718

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_03.hex_6a.Def_D1Bound5_SmallPairLightData7LeftCached_Definitions
import Definitions.hex_de.hex_a9.Def_D1Bound5_SmallPairLightData7LeftRows_Definitions
import Definitions.hex_8c.hex_da.Def_D1Bound5_SmallPairLightData7Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared7.sieve 24
      (PairLightPrepared7.leftCached.drop 388)
      (PairLightPrepared7.leftRows.drop 388) = true := by
  first | rfl | decide
