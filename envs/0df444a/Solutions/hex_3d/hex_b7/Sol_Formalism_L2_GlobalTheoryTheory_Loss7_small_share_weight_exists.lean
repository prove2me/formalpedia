-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss7.small_share_weight_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:59:25.364449+00:00
-- url     : https://prove2.me/submissions/7bd1bd4b-e55c-4a8c-908b-7c8a747b5b24

import Definitions.hex_b4.hex_75.Def_Formalism_LocalToGlobal_GlobalTheory_SmallShareWeightExists
import Definitions.hex_a3.hex_ce.Def_Formalism_SharpRestriction_GlobalSchurBounds_WeightVectorSmallSharesEight
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Definitions.hex_37.hex_12.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_DiscriminantSettingSatisfied
import Definitions.hex_fa.hex_7f.Def_Formalism_LocalToGlobal_GlobalTheory_LossRequirementsOfSmallShares
import Theorems.hex_0f.hex_1b.Thm_Formalism_L2_GlobalTheoryTheory_Loss7_chosenW_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Loss7
open Formalism.BasicNotions Formalism.MainNotions Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.PrimeWindowSizeBounds Formalism.LFunctionChainParameters.SmallOrderPrimeLosses Formalism.L2.GlobalTheoryTheory.Loss
namespace Formalism.L2.GlobalTheoryTheory.Loss7
theorem _root_.solution : SmallShareWeightExists := fun _ Fm hG => chosenW_of Fm hG
end Formalism.L2.GlobalTheoryTheory.Loss7
