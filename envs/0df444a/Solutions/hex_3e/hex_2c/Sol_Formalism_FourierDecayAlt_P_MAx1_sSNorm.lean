-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.sSNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T08:21:01.397243+00:00
-- url     : https://prove2.me/submissions/a0863c79-2db2-49d5-9762-ffae90416711

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_d2.hex_c4.Thm_Formalism_FourierDecayAlt_P_MAx1_ioR_sR
import Theorems.hex_4d.hex_b7.Thm_Formalism_FourierDecayAlt_P_MAx1_ioR_diag
import Theorems.hex_56.hex_81.Thm_Formalism_FourierDecayAlt_P_MAx1_ioR_transpose
import Theorems.hex_3e.hex_48.Thm_Formalism_FourierDecayAlt_P_Mx4_ioR_diag
import Theorems.hex_20.hex_36.Thm_Formalism_FourierDecayAlt_P_Mx4_ioR_sR
import Theorems.hex_a1.hex_20.Thm_Formalism_FourierDecayAlt_P_Mx4_ioR_transpose
import Theorems.hex_22.hex_28.Thm_Formalism_FourierDecayAlt_P_Mx4_r_norm
import Theorems.hex_2a.hex_d3.Thm_Formalism_FourierDecayAlt_P_Mx4_r_normDown
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1
open Formalism.FourierDecayAlt Finset Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.W Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
noncomputable section
variable (P : Par) (D : DAlg P.r) [hF : Fact (D.Laws P.TT)]
namespace Formalism.FourierDecayAlt.P.MAx1
theorem _root_.solution : SSNorm := by
  intro P D _ hP l hl
  constructor
  · rw [← ioR_sR P D l, ← ioR_transpose, ← map_mul, Mx4.r_norm P hP l hl, ioR_diag]
  · rw [← ioR_sR P D l, ← ioR_transpose, ← map_mul, Mx4.r_normDown P hP l hl, ioR_diag]
end Formalism.FourierDecayAlt.P.MAx1
