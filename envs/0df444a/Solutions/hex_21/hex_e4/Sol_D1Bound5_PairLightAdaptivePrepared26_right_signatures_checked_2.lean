-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared26.right_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:13.83074+00:00
-- url     : https://prove2.me/submissions/1217cd26-2d97-400f-b318-55be8ca2299d

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_46.hex_ef.Def_D1Bound5_SmallPairLightData26_Definitions_001
import Definitions.hex_a4.hex_f5.Def_D1Bound5_SmallPairLightData26_Definitions_008
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared26.rightCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared26.sieve x.1)) = true := by
  first | rfl | decide
