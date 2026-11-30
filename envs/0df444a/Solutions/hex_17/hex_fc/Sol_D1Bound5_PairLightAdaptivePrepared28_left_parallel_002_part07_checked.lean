-- Prove2me | solution 1 for D1Bound5.PairLightAdaptivePrepared28.left_parallel_002_part07_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T04:33:40.223727+00:00
-- url     : https://prove2.me/submissions/c88bcc22-afbc-458a-b4b5-1494c493237a

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_62.hex_b9.Def_D1Bound5_SmallPairLightData28LeftCached_Definitions
import Definitions.hex_1f.hex_24.Def_D1Bound5_SmallPairLightData28LeftRows_Definitions
import Definitions.hex_24.hex_69.Def_D1Bound5_SmallPairLightData28Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared28
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Original heads 268 through 279, with every original tail comparison. -/
theorem _root_.solution :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared28.sieve 12
      (PairLightPrepared28.leftCached.drop 268) (PairLightPrepared28.leftRows.drop 268) = true := by
  decide +kernel

end D1Bound5.PairLightAdaptivePrepared28
end
