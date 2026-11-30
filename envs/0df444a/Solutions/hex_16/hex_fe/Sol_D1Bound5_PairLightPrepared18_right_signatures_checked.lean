-- Prove2me | solution 1 for D1Bound5.PairLightPrepared18.right_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:22:57.350773+00:00
-- url     : https://prove2.me/submissions/05026566-d007-478e-ba81-2010662dfcde

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_f0.hex_44.Def_D1Bound5_SmallPairLightData18_Definitions_001
import Definitions.hex_a8.hex_ad.Def_D1Bound5_SmallPairLightData18_Definitions_004
import Theorems.hex_08.hex_7c.Thm_D1Bound5_PairLightAdaptivePrepared18_right_signatures_checked

section
namespace D1Bound5.PairLightPrepared18
set_option maxRecDepth 100000
set_option maxHeartbeats 0



theorem _root_.solution :
    (rightCached.all fun x => decide (x.2 = pairLightCoordinateSignature sieve x.1)) = true :=
  PairLightAdaptivePrepared18.right_signatures_checked





end D1Bound5.PairLightPrepared18
end
