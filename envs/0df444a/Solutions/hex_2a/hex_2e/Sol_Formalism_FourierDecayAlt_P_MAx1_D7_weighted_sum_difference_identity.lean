-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.D7.weighted_sum_difference_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:01:38.971812+00:00
-- url     : https://prove2.me/submissions/59fd30ee-1418-495e-adeb-d3d05511d0b9

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_73.hex_b9.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_absLS
import Theorems.hex_f0.hex_1e.Thm_Formalism_FourierDecayAlt_P_Mx7_absLS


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
theorem _root_.solution (G b N S X Xp E : R) (hNS : N * S = S * N - b * S) (hbS : b * S = S * b)
    (hXS : X * S = S * Xp) (hSG : S * G = G * S) (hEN : Commute E N) (hEb : Commute E b) (c : ℂ) :
    G * X * (-N - c • b) * (S * E) = S * G * (Xp * E * ((-N - c • b) + b)) := by
  have hE : ((-N - c • b) + b) * E = E * ((-N - c • b) + b) :=
    (((hEN.neg_right).sub_right (hEb.smul_right c)).add_right hEb).eq.symm
  calc G * X * (-N - c • b) * (S * E) = G * X * ((-N - c • b) * S) * E := by simp only [mul_assoc]
    _ = G * (X * S) * (((-N - c • b) + b) * E) := by rw [absLS b N S hNS hbS]; simp only [mul_assoc]
    _ = G * (S * Xp) * (E * ((-N - c • b) + b)) := by rw [hXS, hE]
    _ = (G * S) * (Xp * E * ((-N - c • b) + b)) := by simp only [mul_assoc]
    _ = _ := by rw [← hSG]
end Formalism.FourierDecayAlt.P.MAx1.D7
