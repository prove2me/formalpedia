-- Prove2me | solution 1 for GlobalTheory.T.choice_of_tops
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:38:26.366129+00:00
-- url     : https://prove2.me/submissions/583ed67e-ff42-4588-b84e-5947c003d111

import Mathlib
import Definitions.hex_c2.hex_90.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ChoiceOfTops
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_b8.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ChoiceOfTopsStatement
import Theorems.hex_dd.hex_1c.Thm_GlobalTheory_RandomTops_prob_not_good_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.NT Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.BasicNotions NumberField IsDedekindDomain
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Formalism.G0.TileConditionFailureProbBound := by
  first | exact @GlobalTheory.RandomTops.prob_not_good_le | exact GlobalTheory.RandomTops.prob_not_good_le | (intros; apply GlobalTheory.RandomTops.prob_not_good_le <;> assumption)
end _root_.GlobalTheory.T
