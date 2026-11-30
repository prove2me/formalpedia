-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.LemmaJ.rootJac_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:40:34.473135+00:00
-- url     : https://prove2.me/submissions/2d49210e-2a07-42cc-8b28-0bd62637d4be

import Definitions.hex_23.hex_57.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AmpRelAtPt
import Definitions.hex_e7.hex_57.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AmpRootJac
import Definitions.hex_86.hex_1b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AmpRootHaar
import Definitions.hex_d0.hex_2d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AmpOrbQuot
import Definitions.hex_62.hex_85.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpRootCut
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_84.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_RowsFinalAmpRoot
import Theorems.hex_c2.hex_5c.Thm_amplifier_root_jacobian


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.LemmaJ
namespace Formalism.MainNotions.S.Pv.LemmaJ
theorem _root_.solution : RootJac := (show PI.AmpRoot.RootJac ↔ RootJac from Iff.rfl).mp _root_.amplifier_root_jacobian
end Formalism.MainNotions.S.Pv.LemmaJ
