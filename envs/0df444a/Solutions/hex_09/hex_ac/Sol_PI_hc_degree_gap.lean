-- Prove2me | solution 1 for PI.hc_degree_gap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:50:53.804584+00:00
-- url     : https://prove2.me/submissions/7bfe7851-f458-429c-a6a1-be2128acce85

import Definitions.hex_7d.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalDegreeGap_HCFdegRGapHolds
import Definitions.hex_84.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalDegreeGap_DimensionBoundOfGapUniform
import Definitions.hex_82.hex_46.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalDegreeGap_DimensionFamilyOfWeylMultiplicity
import Definitions.hex_62.hex_53.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_TheoremThreeHypothesesOfMultiplicity
import Definitions.hex_64.hex_73.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HCFdegRGap
import Theorems.hex_5c.hex_3d.Thm_PI_UnitaryGroupMassFormula_HCFdegRGap_hCFdegRGap_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI
namespace PI
theorem _root_.solution : PI.UnitaryGroupMassFormula.HCFdegRGap.HCFdegRGap :=
  PI.UnitaryGroupMassFormula.HCFdegRGap.hCFdegRGap_holds
end PI
