-- Prove2me | solution 1 for Formalism.L2.G.Model.edgePlane
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:41:58.501132+00:00
-- url     : https://prove2.me/submissions/91484391-71e0-4d68-9b00-93eab230d31a

import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgePlane
import Definitions.hex_77.hex_79.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_EdgePlane
import Theorems.hex_cc.hex_18.Thm_Formalism_MainNotions_Pf14_edgePlane


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
namespace Formalism.L2.G.Model
theorem _root_.solution : Formalism.MainNotions.G.EdgePlane := Formalism.MainNotions.Pf14.edgePlane
end Formalism.L2.G.Model
