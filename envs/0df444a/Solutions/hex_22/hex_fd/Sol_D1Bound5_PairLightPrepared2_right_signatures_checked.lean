-- Prove2me | solution 1 for D1Bound5.PairLightPrepared2.right_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T02:34:37.487975+00:00
-- url     : https://prove2.me/submissions/735ec2c2-c370-4522-99d9-b991c5b0ff47

import Init
import Mathlib.Data.List.Basic
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_81.hex_3c.Def_D1Bound5_SmallPairLightData2_Definitions_001
import Definitions.hex_84.hex_44.Def_D1Bound5_SmallPairLightData2_Definitions_004
import Theorems.hex_de.hex_7e.Thm_D1Bound5_PairLightAdaptivePrepared2_right_signatures_checked

section
namespace D1Bound5.PairLightPrepared2
set_option maxRecDepth 100000
set_option maxHeartbeats 0



theorem _root_.solution :
    (rightCached.all fun x => decide (x.2 = pairLightCoordinateSignature sieve x.1)) = true :=
  PairLightAdaptivePrepared2.right_signatures_checked





end D1Bound5.PairLightPrepared2
end
