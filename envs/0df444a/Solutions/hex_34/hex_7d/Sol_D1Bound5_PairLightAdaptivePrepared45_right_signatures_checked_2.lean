-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared45.right_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:14.018051+00:00
-- url     : https://prove2.me/submissions/6303cd97-33b7-4888-99ed-920b8768de1f

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_8d.hex_86.Def_D1Bound5_SmallPairLightData45_Definitions_001
import Definitions.hex_af.hex_17.Def_D1Bound5_SmallPairLightData45_Definitions_004
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared45.rightCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared45.sieve x.1)) = true := by
  first | rfl | decide
