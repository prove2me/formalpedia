-- Prove2me | solution 1 for D1Bound5.PairLightClosurePrepared14.chunk15_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T05:08:05.497314+00:00
-- url     : https://prove2.me/submissions/3688b86f-0d49-4d8b-a49d-8399930120ca

import Init
import Definitions.hex_6a.hex_74.Def_D1Bound5_PairLightClosure_Definitions
import Definitions.hex_1c.hex_07.Def_D1Bound5_SmallPairPureClosureData14Destinations_Definitions
import Definitions.hex_d2.hex_34.Def_D1Bound5_SmallPairPureClosureData14Vertices_Definitions
import Definitions.hex_74.hex_a0.Def_D1Bound5_SmallPairPureClosureData14_Definitions

section
namespace D1Bound5.PairLightClosurePrepared14
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Both signs retain the full original global destination vertex list. -/
theorem _root_.solution :
    pairLightIndexedWitnessesPrefixBool 0 2 a b anchorRoot (10^1100) vertices 33
      (witnesses.drop 960) (destinations.drop 960) = true := by
  decide +kernel

end D1Bound5.PairLightClosurePrepared14
end
