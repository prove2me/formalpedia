-- Prove2me | solution 1 for D1Bound5.PairLightAdaptivePrepared23.right_parallel_002_part05_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T04:30:20.730055+00:00
-- url     : https://prove2.me/submissions/edfc9533-8a3a-4297-a39e-94b7a5d20b4d

import Init
import Definitions.hex_87.hex_69.Def_D1Bound5_PairLightArithmeticChunks_Definitions
import Definitions.hex_e4.hex_ed.Def_D1Bound5_PairLightArithmetic_Definitions
import Definitions.hex_25.hex_b1.Def_D1Bound5_SmallPairLightData23RightCached_Definitions
import Definitions.hex_bf.hex_e8.Def_D1Bound5_SmallPairLightData23RightRows_Definitions
import Definitions.hex_71.hex_00.Def_D1Bound5_SmallPairLightData23Sieve_Definitions

section
namespace D1Bound5.PairLightAdaptivePrepared23
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Original heads 274 through 285, with every original tail comparison. -/
theorem _root_.solution :
    pairLightSelectedFloorPrefixBool 1 1 PairLightPrepared23.sieve 12
      (PairLightPrepared23.rightCached.drop 274) (PairLightPrepared23.rightRows.drop 274) = true := by
  decide +kernel

end D1Bound5.PairLightAdaptivePrepared23
end
