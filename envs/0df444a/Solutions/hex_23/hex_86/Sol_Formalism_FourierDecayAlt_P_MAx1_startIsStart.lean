-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.startIsStart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:32:10.916161+00:00
-- url     : https://prove2.me/submissions/8dcb2da5-acb2-4a65-8ca1-816f3d68743a

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_5a.hex_16.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_qQHerm
import Theorems.hex_35.hex_13.Thm_Formalism_FourierDecayAlt_P_MAx1_qQHerm
import Theorems.hex_b0.hex_d6.Thm_Formalism_FourierDecayAlt_P_MAx1_qQRTT
import Theorems.hex_44.hex_c2.Thm_Formalism_FourierDecayAlt_P_MAx1_qQDet
import Theorems.hex_79.hex_aa.Thm_Formalism_FourierDecayAlt_P_MAx1_startIsStartAssemble
import Theorems.hex_7b.hex_cc.Thm_Formalism_FourierDecayAlt_P_Mx5_qQHerm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1
open Formalism.FourierDecayAlt Finset Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.W Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
namespace Formalism.FourierDecayAlt.P.MAx1
theorem _root_.solution : StartIsStart := startIsStartAssemble qQHerm qQRTT qQDet
end Formalism.FourierDecayAlt.P.MAx1
