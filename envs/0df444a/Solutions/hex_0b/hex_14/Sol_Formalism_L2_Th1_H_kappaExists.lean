-- Prove2me | solution 1 for Formalism.L2.Th1.H.kappaExists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:03:52.683893+00:00
-- url     : https://prove2.me/submissions/325acfc8-8339-4330-ba03-9568103182bb

import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_8b.hex_99.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnitDetRoot
import Definitions.hex_f2.hex_bf.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_FinalKappa
import Theorems.hex_93.hex_eb.Thm_unit_det_root_of_unity


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.H
namespace Formalism.L2.Th1.H
theorem _root_.solution : KappaExists := unit_det_root_of_unity
end Formalism.L2.Th1.H
