-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss7.term_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:32:28.251588+00:00
-- url     : https://prove2.me/submissions/6eb5cc57-0491-4af7-a9e4-326b3f076bf2

import Definitions.hex_b4.hex_75.Def_Formalism_LocalToGlobal_GlobalTheory_SmallShareWeightExists
import Definitions.hex_a3.hex_ce.Def_Formalism_SharpRestriction_GlobalSchurBounds_WeightVectorSmallSharesEight
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Definitions.hex_37.hex_12.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_DiscriminantSettingSatisfied
import Definitions.hex_fa.hex_7f.Def_Formalism_LocalToGlobal_GlobalTheory_LossRequirementsOfSmallShares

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
theorem _root_.solution (θ s : ℝ) (hθ : 0 < θ) (hs : 0 ≤ s) : ((if θ < s then 2 else 0) + 4 * s : ℝ) ≤ (2 / θ + 4) * s := by
  split_ifs with h
  · have h2 : 2 ≤ 2 / θ * s := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hθ]
      linarith
    rw [add_mul]
    linarith
  · have h2 : 0 ≤ 2 / θ * s := by positivity
    rw [add_mul]
    linarith
end Formalism.L2.GlobalTheoryTheory.Loss7
