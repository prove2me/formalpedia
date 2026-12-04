-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.closed_of_open_conditions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:47:55.929873+00:00
-- url     : https://prove2.me/submissions/880a54ee-3e59-450e-9f56-d3db76188ed2

import Definitions.hex_57.hex_92.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_SegmentWeightedCountingBoundOfAllRemainingBounds
import Definitions.hex_30.hex_31.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RatioConditionOfSegFacts
import Definitions.hex_0c.hex_18.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_ClosedOfOpenConditions
import Theorems.hex_1b.hex_5b.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_restAllE_of_open
import Theorems.hex_fb.hex_72.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_theorem_A_closed_of_all_remaining_bounds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h : RestOpenE D) : IntegralityFromMetricForLargeConstants D :=
  theorem_A_closed_of_all_remaining_bounds D (restAllE_of_open D h)
end Formalism.MainNotions.G.SymmetricFormBlocks
