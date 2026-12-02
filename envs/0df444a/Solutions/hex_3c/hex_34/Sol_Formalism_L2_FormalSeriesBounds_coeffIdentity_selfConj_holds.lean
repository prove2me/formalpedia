-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.coeffIdentity_selfConj_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:14:58.578076+00:00
-- url     : https://prove2.me/submissions/64f60292-2540-4afb-9b2a-66c354c8e00a

import Definitions.hex_9d.hex_67.Def_Formalism_SharpRestriction_GrowthBounds_CoeffGaugeSquareLowDegree
import Definitions.hex_54.hex_ce.Def_Formalism_SharpRestriction_GrowthBounds_GenIntSPsubst
import Definitions.hex_41.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_CoeffIdentitySelfConjHolds
import Theorems.hex_6c.hex_5b.Thm_Formalism_L2_FormalSeriesBounds_coeffIdentity_selfConj_of_two
import Theorems.hex_9e.hex_2e.Thm_Formalism_L2_FormalSeriesBounds_generic_point_unit_congruence
import Theorems.hex_7e.hex_14.Thm_Formalism_L2_FormalSeriesBounds_r1sHLin_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution : CoefficientIdentitySelfConjugate := coeffIdentity_selfConj_of_two r1sHLin_holds generic_point_unit_congruence
end Formalism.L2.FormalSeriesBounds
