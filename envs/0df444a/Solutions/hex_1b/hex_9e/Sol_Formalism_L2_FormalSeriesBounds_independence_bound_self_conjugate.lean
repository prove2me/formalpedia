-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.independence_bound_self_conjugate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:23:32.340505+00:00
-- url     : https://prove2.me/submissions/af29f9f3-9c78-494d-bab4-5261f1a30812

import Definitions.hex_9d.hex_67.Def_Formalism_SharpRestriction_GrowthBounds_CoeffGaugeSquareLowDegree
import Definitions.hex_54.hex_ce.Def_Formalism_SharpRestriction_GrowthBounds_GenIntSPsubst
import Definitions.hex_41.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_CoeffIdentitySelfConjHolds
import Theorems.hex_3c.hex_34.Thm_Formalism_L2_FormalSeriesBounds_coeffIdentity_selfConj_holds
import Theorems.hex_43.hex_ec.Thm_Formalism_L2_FormalSeriesBounds_independence_bound_self_conj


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
theorem _root_.solution : IndependenceBoundSelfConjugate := independence_bound_self_conj coeffIdentity_selfConj_holds
end Formalism.L2.FormalSeriesBounds
