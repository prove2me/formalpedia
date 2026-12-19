-- Prove2me | solution 1 for GlobalTheory.T.flag_independence
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T03:54:27.917114+00:00
-- url     : https://prove2.me/submissions/4b794382-7a10-4197-8caf-321377874380

import Mathlib
import Definitions.hex_92.hex_12.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FlagIndependence
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_70.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FlagIndependenceStatement
import Theorems.hex_ea.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_Num_CutClosed_main
import Theorems.hex_8e.hex_53.Thm_GlobalTheory_CompanionTheory_Ar_Num_PairNumberPullback_main
import Theorems.hex_d2.hex_dd.Thm_GlobalTheory_CompanionTheory_CommAlg_BlowUpFibre_main
import Theorems.hex_88.hex_e1.Thm_GlobalTheory_CompanionTheory_CommAlg_FlagIndependence_main
import Theorems.hex_fe.hex_54.Thm_P2M_GroundTheory_Heights__Heights_GramPivotProduct_main_cb7868b60e1a
import Theorems.hex_c7.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_main_6557a1457b08
import Theorems.hex_c4.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_Model_SpreadHomSectionsLoc_main_de3e7704d2b0
import Theorems.hex_21.hex_5a.Thm_ReciprocityTheory_GeometryOfNumbersTheory_SimplexSum_main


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
theorem _root_.solution : GroundTheory.Heights₂.Heights.NumbersDVR.FlagIndependence.Statement := by
  first | exact @GlobalTheory.CompanionTheory.CommAlg.FlagIndependence.main | exact GlobalTheory.CompanionTheory.CommAlg.FlagIndependence.main | (intros; apply GlobalTheory.CompanionTheory.CommAlg.FlagIndependence.main <;> assumption)
end _root_.GlobalTheory.T
