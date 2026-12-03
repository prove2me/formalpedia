-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.lams_sc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:21:38.165721+00:00
-- url     : https://prove2.me/submissions/73c1df64-a447-48a1-8af4-6974810e8b63

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_69.hex_df.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_kap_sc
import Theorems.hex_66.hex_4b.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_kap_sc
import Theorems.hex_0d.hex_95.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_Ss_sc
import Theorems.hex_15.hex_b8.Thm_Formalism_FourierDecayAlt_P_Mx5_kap_sc
import Theorems.hex_1d.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_Ss_sc
import Theorems.hex_0a.hex_99.Thm_Formalism_FourierDecayAlt_P_Mx6_kap_sc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations
open Matrix Finset Polynomial
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
noncomputable section
variable (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)]
namespace Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations
theorem _root_.solution (j : ℕ) (u : ℂ) (a : D.Pr) : lams P D j u * sc P D a = sc P D a * lams P D j u := by
  unfold lams; rw [mul_assoc, kap_sc, ← mul_assoc, Ss_sc, mul_assoc]
end Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations
