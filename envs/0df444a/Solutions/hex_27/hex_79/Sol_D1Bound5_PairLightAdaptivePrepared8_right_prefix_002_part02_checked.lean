-- Prove2me | solution 1 for D1Bound5.PairLightAdaptivePrepared8.right_prefix_002_part02_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T05:29:55.601833+00:00
-- url     : https://prove2.me/submissions/3fa264a5-be54-480a-af5d-dbee338431b8

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_0d.hex_69.Def_D1Bound5_SmallPairLightData8RightCached_Definitions
import Definitions.hex_28.hex_4c.Def_D1Bound5_SmallPairLightData8RightRows_Definitions
import Definitions.hex_b1.hex_34.Def_D1Bound5_SmallPairLightData8Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared8
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Original heads 143 through 154, retaining complete original tails. -/
theorem _root_.solution :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared8.sieve 12
      (PairLightPrepared8.rightCached.drop 143)
      (PairLightPrepared8.rightRows.drop 143) = true := by
  decide +kernel

end D1Bound5.PairLightAdaptivePrepared8
end
