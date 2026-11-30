-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.room_off_grid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T07:47:47.582053+00:00
-- url     : https://prove2.me/submissions/92cc5ae7-d3d9-42cc-9642-27e7e7527e9b

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_23.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RoomOffGridSymmetric
import Theorems.hex_fe.hex_c3.Thm_Formalism_FourierDecayAlt_P_PBD_roomOffGrid

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.P.PBD.RoomOffGrid := Formalism.FourierDecayAlt.P.PBD.roomOffGrid
end Formalism.FourierDecayAlt.P
