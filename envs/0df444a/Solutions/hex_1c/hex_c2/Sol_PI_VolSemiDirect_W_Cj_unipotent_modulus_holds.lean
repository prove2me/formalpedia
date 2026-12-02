-- Prove2me | solution 1 for PI.VolSemiDirect.W.Cj.unipotent_modulus_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T09:42:58.948268+00:00
-- url     : https://prove2.me/submissions/e5dfc22f-452b-4769-a3e9-fd4076912980

import Mathlib
import Definitions.hex_04.hex_3f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_BVRApply
import Definitions.hex_1a.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_GlGeneratedTransvectionsDiag
import Definitions.hex_85.hex_97.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_UniHaar
import Definitions.hex_85.hex_f9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_TraceGramNondegenerate
import Definitions.hex_ea.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_HasStableRangeOne
import Definitions.hex_90.hex_78.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_OrthogonalInvarianceOfStableRankOne
import Theorems.hex_82.hex_b9.Thm_PI_VolSemiDirect_W_Cj_unipotent_modulus_of_stable_rank_one
import Theorems.hex_61.hex_59.Thm_PI_VolSemiDirect_W_SR_stable_rank_one_adeles


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.VolSemiDirect PI.VolSemiDirect.W PI.VolSemiDirect.W.Cj
namespace PI.VolSemiDirect.W.Cj
theorem _root_.solution : VMod := unipotent_modulus_of_stable_rank_one PI.VolSemiDirect.W.SR.stable_rank_one_adeles
end PI.VolSemiDirect.W.Cj
