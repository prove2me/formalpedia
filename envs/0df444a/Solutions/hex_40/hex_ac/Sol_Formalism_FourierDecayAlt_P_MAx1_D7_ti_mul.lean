-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.D7.ti_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:06:18.505683+00:00
-- url     : https://prove2.me/submissions/c2995540-72a5-4085-aba8-e964410c7c75

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_26.hex_16.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_kap_mul
import Theorems.hex_26.hex_cd.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_kap_mul
import Theorems.hex_06.hex_02.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_kap_comm_sc
import Theorems.hex_c7.hex_02.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_absTi
import Theorems.hex_2b.hex_72.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_kap_mul
import Theorems.hex_43.hex_1c.Thm_Formalism_FourierDecayAlt_P_Mx5_kap_mul
import Theorems.hex_fb.hex_7f.Thm_Formalism_FourierDecayAlt_P_Mx6_kap_mul
import Theorems.hex_bc.hex_d9.Thm_Formalism_FourierDecayAlt_P_Mx7_absTi
import Theorems.hex_28.hex_6a.Thm_Formalism_FourierDecayAlt_P_Mx7_kap_comm_sc
import Theorems.hex_a1.hex_14.Thm_Formalism_FourierDecayAlt_P_Mx7_kap_mul
import Theorems.hex_4a.hex_c9.Thm_Formalism_FourierDecayAlt_P_Mx8_kap_comm_sc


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
theorem _root_.solution (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)] (a b : ℂ) :
    ti P D a * ti P D b = ggiA P D * ggiA P D * kap P D fun π => (xC P π a)⁻¹ * (xC P π b)⁻¹ := by
  unfold ti
  have c : Commute (kap P D fun π => (xC P π a)⁻¹) (ggiA P D) := kap_comm_sc P D _ _
  rw [absTi _ _ _ c, kap_mul P D _ _ _ (fun π => rfl)]
end Formalism.FourierDecayAlt.P.MAx1.D7
