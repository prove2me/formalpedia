-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.D5.leading_term_upper_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:53:17.169161+00:00
-- url     : https://prove2.me/submissions/465ab4ca-57f7-4e0f-baf5-5ed6495b3139

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_ce.hex_89.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_mul_const
import Theorems.hex_0a.hex_55.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_lead_xEx
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_d6.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul_const
import Theorems.hex_5d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_sum
import Theorems.hex_8e.hex_f5.Thm_Formalism_FourierDecayAlt_P_Mx5_lead_xEx
import Theorems.hex_ba.hex_74.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sum
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_b6.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open  Formalism.FourierDecayAlt Matrix Finset Polynomial
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.D5
noncomputable section
variable (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)]
namespace Formalism.FourierDecayAlt.P.MAx1.D5
theorem _root_.solution (m : ℕ) (hm : P.k - 1 < m) : Lead m (0 : A P D) (S12 P D) :=
  (Lead.sum _ _ fun l _ => ((lead_xEx P D {l} m hm).mul_const (star (SS P D l))).congr rfl (zero_mul _)
    fun _ => rfl).congr rfl rfl fun _ => rfl
end Formalism.FourierDecayAlt.P.MAx1.D5
