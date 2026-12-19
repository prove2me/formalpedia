-- Prove2me | solution 1 for GlobalTheory.T.scalar_quotient_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T04:32:28.657366+00:00
-- url     : https://prove2.me/submissions/ac0013cb-f37e-4b4e-81a5-a3dc6521879c

import Mathlib
import Definitions.hex_4a.hex_49.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ScalarQuotientStatement
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_ff.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ScalarQuotientStatementStatement
import Theorems.hex_ea.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_Num_CutClosed_main
import Theorems.hex_8e.hex_53.Thm_GlobalTheory_CompanionTheory_Ar_Num_PairNumberPullback_main
import Theorems.hex_f2.hex_27.Thm_GlobalTheory_CompanionTheory_Ar_Num_ScalarFlags_main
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
theorem _root_.solution : GroundTheory.Heights₂.Heights.NumbersDVR.ScalarQuotient.Statement := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Num.ScalarFlags.main | exact GlobalTheory.CompanionTheory.Ar.Num.ScalarFlags.main | (intros; apply GlobalTheory.CompanionTheory.Ar.Num.ScalarFlags.main <;> assumption)
end _root_.GlobalTheory.T
