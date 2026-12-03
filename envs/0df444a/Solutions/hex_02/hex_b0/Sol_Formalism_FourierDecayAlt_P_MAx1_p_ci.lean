-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.p_ci
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:21:52.595036+00:00
-- url     : https://prove2.me/submissions/85beaf62-fcb0-47e7-8b70-08cf0f4796b9

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_f4.hex_ee.Thm_Formalism_FourierDecayAlt_P_MAx1_multiplierPair_neg
import Theorems.hex_3b.hex_56.Thm_Formalism_FourierDecayAlt_P_MAx1_der_fn
import Theorems.hex_a7.hex_e7.Thm_Formalism_FourierDecayAlt_P_MAx1_eci
import Theorems.hex_b2.hex_5c.Thm_Formalism_FourierDecayAlt_P_MAx1_partialDeriv_def
import Theorems.hex_e0.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx2_der_fn
import Theorems.hex_58.hex_80.Thm_Formalism_FourierDecayAlt_P_Mx2_eci
import Theorems.hex_95.hex_a9.Thm_Formalism_FourierDecayAlt_P_Mx2_multiplierPair_neg
import Theorems.hex_cf.hex_7d.Thm_Formalism_FourierDecayAlt_P_Mx2_partialDeriv_def
import Theorems.hex_be.hex_1e.Thm_Formalism_FourierDecayAlt_P_Mx4_der_fn
import Theorems.hex_f7.hex_b3.Thm_Formalism_FourierDecayAlt_P_Mx4_eci
import Theorems.hex_99.hex_84.Thm_Formalism_FourierDecayAlt_P_Mx4_multiplierPair_neg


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
variable {r : ℕ} (D : DAlg r)
variable {D} {TT : ℝ} (hL : D.Laws TT)
include hL
namespace Formalism.FourierDecayAlt.P.MAx1
theorem _root_.solution (l : Fin r) : D.pP l * D.ciP l = D.ciP l * D.pP l - D.ciP l := by
  rw [partialDeriv_def, DAlg.ciP, der_fn hL, eci hL, eci hL, if_pos rfl, if_pos rfl, one_mul, one_mul, sub_eq_add_neg, multiplierPair_neg]
end Formalism.FourierDecayAlt.P.MAx1
