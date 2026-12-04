-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.D7.compC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:39:29.563684+00:00
-- url     : https://prove2.me/submissions/b4a9e37b-45e6-4e08-a106-b72a05798d15

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_82.hex_64.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_sum_anti
import Theorems.hex_b0.hex_77.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_compC_diag
import Theorems.hex_7b.hex_53.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_compC_off
import Theorems.hex_3c.hex_84.Thm_Formalism_FourierDecayAlt_P_Mx7_compC_diag
import Theorems.hex_2f.hex_60.Thm_Formalism_FourierDecayAlt_P_Mx7_compC_off
import Theorems.hex_0d.hex_c1.Thm_Formalism_FourierDecayAlt_P_Mx7_sum_anti


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.D7
open  Formalism.FourierDecayAlt Finset
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
namespace Formalism.FourierDecayAlt.P.MAx1.D7
theorem _root_.solution (hSh : SSShift) (hC : SSComm) (hR : RhoUp) (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)] (hP : P.OK) (u v : ℂ) :
    weightedSumBis P D u * weightedSumBis P D v = weightedSumBis P D v * weightedSumBis P D u := by
  unfold weightedSumBis
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib]
  apply sum_anti
  intro l hl j hj
  by_cases hjl : j = l
  · subst hjl
    rw [compC_diag hSh hR P D u v j, sub_self, add_zero]
  · exact compC_off hSh hC hR P D hP u v l j hl hj hjl
end Formalism.FourierDecayAlt.P.MAx1.D7
