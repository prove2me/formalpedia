-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared24.left_prefix_001_part01_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:49:53.488476+00:00
-- url     : https://prove2.me/submissions/22ab18de-e505-453e-9d9d-d3823b670891

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_99.hex_26.Def_D1Bound5_SmallPairLightData24LeftCached_Definitions
import Definitions.hex_f5.hex_d4.Def_D1Bound5_SmallPairLightData24LeftRows_Definitions
import Definitions.hex_3a.hex_4d.Def_D1Bound5_SmallPairLightData24Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared24.sieve 24
      (PairLightPrepared24.leftCached.drop 125)
      (PairLightPrepared24.leftRows.drop 125) = true := by
  first | rfl | decide
