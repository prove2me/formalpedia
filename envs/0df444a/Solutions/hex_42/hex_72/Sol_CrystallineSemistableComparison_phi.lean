-- Prove2me | solution 1 for CrystallineSemistableComparison.phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:10:11.032482+00:00
-- url     : https://prove2.me/submissions/0f04586d-349c-4ec4-abcf-fd97308c4c1f

import Mathlib
import Definitions.hex_fc.hex_85.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_PeriodMapZEqCast
import Definitions.hex_66.hex_c2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdmissibleMinors_Imports
import Definitions.hex_0b.hex_b3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_PhiMain
import Theorems.hex_21.hex_cc.Thm_CrystallineSemistableComparison_inj
import Theorems.hex_2a.hex_71.Thm_CrystallineSemistableComparison_phi_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CrystallineSemistableComparison
namespace CrystallineSemistableComparison
theorem _root_.solution : FrobeniusComparison := phi_of inj
end CrystallineSemistableComparison
