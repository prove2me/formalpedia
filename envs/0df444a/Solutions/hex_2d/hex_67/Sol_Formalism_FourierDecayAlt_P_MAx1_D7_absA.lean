-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.D7.absA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:00:36.794006+00:00
-- url     : https://prove2.me/submissions/331f01ad-4e13-4e60-8076-5c0fccd1b489

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_e5.hex_3b.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_absLG
import Theorems.hex_36.hex_b1.Thm_Formalism_FourierDecayAlt_P_Mx7_absLG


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
variable {R : Type*} [Ring R] [Algebra ℂ R]
namespace Formalism.FourierDecayAlt.P.MAx1.D7
theorem _root_.solution (G b zb N X X' : R) (hNG : N * G = G * N + zb) (hbG : b * G = G * b)
    (hG : Commute X' G) (hb : Commute X' b) (hN : Commute X' N) (hzb : Commute X' zb) (cu cv : ℂ) :
    (G * X * (-N - cu • b)) * (G * X' * (-N - cv • b)) =
      G * (X * X') * ((G * (-N - cu • b) - zb) * (-N - cv • b)) := by
  have hc : (G * (-N - cu • b) - zb) * X' = X' * (G * (-N - cu • b) - zb) :=
    ((hG.mul_right ((hN.neg_right).sub_right (hb.smul_right cu))).sub_right hzb).eq.symm
  calc (G * X * (-N - cu • b)) * (G * X' * (-N - cv • b))
      = G * X * ((-N - cu • b) * G) * X' * (-N - cv • b) := by simp only [mul_assoc]
    _ = G * X * ((G * (-N - cu • b) - zb) * X') * (-N - cv • b) := by
        rw [absLG G b zb N hNG hbG]; simp only [mul_assoc]
    _ = _ := by rw [hc]; simp only [mul_assoc]
end Formalism.FourierDecayAlt.P.MAx1.D7
