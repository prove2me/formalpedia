-- Prove2me | solution 1 for D1Bound5.PairLightAdaptivePrepared12.right_prefix_000_part03_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T05:32:59.464032+00:00
-- url     : https://prove2.me/submissions/4de31ed6-eec8-4898-99d5-69e7e4ee014c

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_2b.hex_09.Def_D1Bound5_SmallPairLightAdaptiveData12_Definitions
import Definitions.hex_76.hex_4e.Def_D1Bound5_SmallPairLightData12_Definitions_001

section
namespace D1Bound5.PairLightAdaptivePrepared12
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Original heads 95 through 135; every head retains its complete original tail. -/
theorem _root_.solution :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared12.sieve 41
      (rightCached000.drop 95) (rightRows000.drop 95) = true := by
  decide +kernel

end D1Bound5.PairLightAdaptivePrepared12
end
