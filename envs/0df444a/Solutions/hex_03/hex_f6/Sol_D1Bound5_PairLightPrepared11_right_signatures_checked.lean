-- Prove2me | solution 1 for D1Bound5.PairLightPrepared11.right_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:26:23.810913+00:00
-- url     : https://prove2.me/submissions/a58c5031-482c-4535-8093-03bc4020d35d

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_b5.hex_5d.Def_D1Bound5_SmallPairLightData11Left_Definitions_001
import Definitions.hex_2e.hex_41.Def_D1Bound5_SmallPairLightData11Right_Definitions_002
import Theorems.hex_ba.hex_a6.Thm_D1Bound5_PairLightAdaptivePrepared11_right_signatures_checked

section
namespace D1Bound5.PairLightPrepared11
set_option maxRecDepth 100000
set_option maxHeartbeats 0



theorem _root_.solution :
    (rightCached.all fun x => decide (x.2 = pairLightCoordinateSignature sieve x.1)) = true :=
  PairLightAdaptivePrepared11.right_signatures_checked





end D1Bound5.PairLightPrepared11
end
