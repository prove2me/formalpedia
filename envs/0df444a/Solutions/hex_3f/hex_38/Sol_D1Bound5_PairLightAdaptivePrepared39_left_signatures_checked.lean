-- Prove2me | solution 1 for D1Bound5.PairLightAdaptivePrepared39.left_signatures_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T05:19:38.751774+00:00
-- url     : https://prove2.me/submissions/be9619d5-c8dd-47bf-b156-8fadcd60febd

import Init
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_73.hex_d5.Def_D1Bound5_SmallPairLightData39LeftCached_Definitions
import Definitions.hex_3d.hex_0b.Def_D1Bound5_SmallPairLightData39Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared39
set_option maxRecDepth 100000
set_option maxHeartbeats 0



theorem _root_.solution :
    (PairLightPrepared39.leftCached.all fun x =>
      decide (x.2 = pairLightCoordinateSignature PairLightPrepared39.sieve x.1)) = true := by
  decide +kernel






end D1Bound5.PairLightAdaptivePrepared39
end
