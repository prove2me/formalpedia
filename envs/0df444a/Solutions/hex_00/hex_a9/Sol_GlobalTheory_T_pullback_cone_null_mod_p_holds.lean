-- Prove2me | solution 1 for GlobalTheory.T.pullback_cone_null_mod_p_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:31:43.404129+00:00
-- url     : https://prove2.me/submissions/aa2827ce-dfd9-47fd-a708-1de9f985bae7

import Mathlib
import Definitions.hex_5c.hex_41.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PullbackConeNullModPHolds
import Mathlib
import Definitions.hex_ba.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullConeNullModP
import Definitions.hex_77.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PullbackConeNullModPHoldsStatement
import Theorems.hex_c7.hex_8c.Thm_GlobalTheory_CompanionTheory_Ar_Giv_pullConeNullModP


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
theorem _root_.solution : GroundTheory.Heights₂.Heights.HilbertSamuel.PullConeNullModP.Statement := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Giv.pullConeNullModP | exact GlobalTheory.CompanionTheory.Ar.Giv.pullConeNullModP | (intros; apply GlobalTheory.CompanionTheory.Ar.Giv.pullConeNullModP <;> assumption)
end _root_.GlobalTheory.T
