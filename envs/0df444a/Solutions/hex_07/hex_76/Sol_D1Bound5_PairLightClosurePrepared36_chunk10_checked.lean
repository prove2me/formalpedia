-- Prove2me | solution 1 for D1Bound5.PairLightClosurePrepared36.chunk10_checked
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T04:56:43.148993+00:00
-- url     : https://prove2.me/submissions/a9366e34-7b9e-4df3-84ff-2746814f42ce

import Init
import Definitions.hex_6a.hex_74.Def_D1Bound5_PairLightClosure_Definitions
import Definitions.hex_18.hex_32.Def_D1Bound5_SmallPairPureClosureData36Destinations_Definitions
import Definitions.hex_f7.hex_ce.Def_D1Bound5_SmallPairPureClosureData36Vertices_Definitions
import Definitions.hex_c2.hex_b4.Def_D1Bound5_SmallPairPureClosureData36_Definitions

section
namespace D1Bound5.PairLightClosurePrepared36
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Both signs retain the full original global destination vertex list. -/
theorem _root_.solution :
    pairLightIndexedWitnessesPrefixBool 1 2 a b anchorRoot (10^1100) vertices 64
      (witnesses.drop 640) (destinations.drop 640) = true := by
  decide +kernel

end D1Bound5.PairLightClosurePrepared36
end
