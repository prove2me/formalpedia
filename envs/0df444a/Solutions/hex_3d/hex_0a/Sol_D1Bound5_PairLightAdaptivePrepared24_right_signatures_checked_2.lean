-- Prove2me | solution 2 for D1Bound5.PairLightAdaptivePrepared24.right_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:47:13.98107+00:00
-- url     : https://prove2.me/submissions/56224d0e-ce9d-40a1-ab91-9e48eb754998

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_55.hex_2d.Def_D1Bound5_SmallPairLightData24RightCached_Definitions
import Definitions.hex_3a.hex_4d.Def_D1Bound5_SmallPairLightData24Sieve_Definitions
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open D1Bound5
theorem solution :
    (PairLightPrepared24.rightCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared24.sieve x.1)) = true := by
  first | rfl | decide
