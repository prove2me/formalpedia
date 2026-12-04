-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.D5.lowering_constant_zeta_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:58:25.83052+00:00
-- url     : https://prove2.me/submissions/9a802d2d-b5e4-4753-969e-ef7775cbbfb6

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_f4.hex_5e.Thm_Formalism_FourierDecayAlt_P_MAx1_nabla_zeta_comm
import Theorems.hex_8c.hex_ac.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_fn_comm
import Theorems.hex_10.hex_63.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_nabla_zeta_comm
import Theorems.hex_d5.hex_9c.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_l0_eq_neg_nabla_sub
import Theorems.hex_c7.hex_98.Thm_Formalism_FourierDecayAlt_P_Fr5_fn_comm
import Theorems.hex_3a.hex_13.Thm_Formalism_FourierDecayAlt_P_Fr6_fn_comm
import Theorems.hex_96.hex_94.Thm_Formalism_FourierDecayAlt_P_Fr9_l0_eq_neg_nabla_sub
import Theorems.hex_f9.hex_16.Thm_Formalism_FourierDecayAlt_P_Mx2_nabla_zeta_comm
import Theorems.hex_d1.hex_28.Thm_Formalism_FourierDecayAlt_P_Mx5_fn_comm
import Theorems.hex_aa.hex_b3.Thm_Formalism_FourierDecayAlt_P_Mx5_l0_eq_neg_nabla_sub
import Theorems.hex_ad.hex_22.Thm_Formalism_FourierDecayAlt_P_Mx5_nabla_zeta_comm
import Theorems.hex_57.hex_49.Thm_Formalism_FourierDecayAlt_P_Mx7_fn_comm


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
theorem _root_.solution (Y : ℂ) : l0A P D Y * zA P D = zA P D * l0A P D Y - 1 := by
  have h : Commute (zbA P D * ggiA P D) (zA P D) := (fn_comm P D _ _ _ _).mul_left (fn_comm P D _ _ _ _)
  rw [l0_eq_neg_nabla_sub, sub_mul, mul_sub, neg_mul, mul_neg, nabla_zeta_comm, smul_mul_assoc, mul_smul_comm, h.eq]
  abel
end Formalism.FourierDecayAlt.P.MAx1.D5
