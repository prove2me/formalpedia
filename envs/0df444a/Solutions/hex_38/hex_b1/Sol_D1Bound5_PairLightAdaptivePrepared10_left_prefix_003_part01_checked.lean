-- Prove2me | solution 1 for D1Bound5.PairLightAdaptivePrepared10.left_prefix_003_part01_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T04:20:23.168815+00:00
-- url     : https://prove2.me/submissions/90d42d5b-95d7-4816-b454-276aee97022e

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_a5.hex_2b.Def_D1Bound5_SmallPairLightData10LeftCached_Definitions
import Definitions.hex_0d.hex_14.Def_D1Bound5_SmallPairLightData10LeftRows_Definitions
import Definitions.hex_c9.hex_64.Def_D1Bound5_SmallPairLightData10Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared10
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Original heads 275 through 295, retaining complete original tails. -/
theorem _root_.solution :
    pairLightSelectedFloorPrefixBool 0 1 PairLightPrepared10.sieve 21
      (PairLightPrepared10.leftCached.drop 275)
      (PairLightPrepared10.leftRows.drop 275) = true := by
  decide +kernel

end D1Bound5.PairLightAdaptivePrepared10
end
