-- Prove2me | solution 1 for GlobalTheory.T.pair_cocycle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T04:00:11.093227+00:00
-- url     : https://prove2.me/submissions/ccb18149-c266-40f5-b121-277fa5f870ff

import Mathlib
import Definitions.hex_df.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PairCocycle
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_0c.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PairCocycleStatement
import Theorems.hex_fb.hex_aa.Thm_GlobalTheory_CompanionTheory_CommAlg_PairCocycleClosed_pairCocycle


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GroundTheory.Heights₂.Heights.NumbersDVR.PairCocycle.Statement := by
  first | exact @GlobalTheory.CompanionTheory.CommAlg.PairCocycleClosed.pairCocycle | exact GlobalTheory.CompanionTheory.CommAlg.PairCocycleClosed.pairCocycle | (intros; apply GlobalTheory.CompanionTheory.CommAlg.PairCocycleClosed.pairCocycle <;> assumption)
end _root_.GlobalTheory.T
