-- Prove2me | solution 1 for D1Bound5.PairLightAdaptivePrepared40.left_prefix_001_part02_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T04:18:34.395502+00:00
-- url     : https://prove2.me/submissions/f2638079-0e67-4e2f-bffb-66b9bf55627a

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_8c.hex_94.Def_D1Bound5_SmallPairLightAdaptiveData40_Definitions
import Definitions.hex_08.hex_93.Def_D1Bound5_SmallPairLightData40_Definitions_001

section
namespace D1Bound5.PairLightAdaptivePrepared40
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Original heads 260 through 359; each retains its entire original tail. -/
theorem _root_.solution :
    pairLightSelectedFloorPrefixBool 1 2 PairLightPrepared40.sieve 100
      (leftCached001.drop 123) (leftRows001.drop 123) = true := by
  decide +kernel

end D1Bound5.PairLightAdaptivePrepared40
end
