-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.nf11
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:15:05.628155+00:00
-- url     : https://prove2.me/submissions/2f75e946-041b-4ff9-93ce-51b568e8f12f

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_82.hex_cf.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_lA_eq
import Theorems.hex_09.hex_ae.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_WB_wC_eq
import Theorems.hex_de.hex_8e.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_L4_xLam
import Theorems.hex_94.hex_4d.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_L4_upper_sum_mul_lambda
import Theorems.hex_e8.hex_f1.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_absN
import Theorems.hex_57.hex_47.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_kap_G
import Theorems.hex_bd.hex_a1.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_nf12
import Theorems.hex_cd.hex_8a.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_coordinate_commute_raising_constant
import Theorems.hex_6c.hex_c2.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_S12_commute_GGinv
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_2c.hex_a9.Thm_Formalism_FourierDecayAlt_P_Mx6_L4_upper_sum_mul_lambda
import Theorems.hex_a7.hex_25.Thm_Formalism_FourierDecayAlt_P_Mx6_L4_xLam
import Theorems.hex_28.hex_12.Thm_Formalism_FourierDecayAlt_P_Mx6_S12_commute_GGinv
import Theorems.hex_5c.hex_da.Thm_Formalism_FourierDecayAlt_P_Mx6_WB_wC_eq
import Theorems.hex_53.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx6_absN
import Theorems.hex_e6.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx6_coordinate_commute_raising_constant
import Theorems.hex_cd.hex_91.Thm_Formalism_FourierDecayAlt_P_Mx6_kap_G
import Theorems.hex_c3.hex_e2.Thm_Formalism_FourierDecayAlt_P_Mx6_lA_eq
import Theorems.hex_bd.hex_86.Thm_Formalism_FourierDecayAlt_P_Mx6_nf12
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_fb.hex_36.Thm_Formalism_FourierDecayAlt_P_Mx7_lA_eq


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
theorem _root_.solution (hN : SSNorm) (hP : P.OK) {u : ℂ} (hu : Good P u) :
    t11 P D u = dA P D u + mt P D u * t22 P D u * lA P D u := by
  rw [← nf12 P D hu, t12, lA_eq, absN _ _ _ _ _ _ _ (coordinate_commute_raising_constant P D u u) (kap_G P D _) (S12_commute_GGinv P D u), L4.xLam P D hu,
    L4.upper_sum_mul_lambda P D hP hu hN, t11, mul_add]
  have e : ggiA P D * (kap P D fun π => wC P π u) = dA P D u + ggiA P D * kap P D fun π =>
      ∑ l ∈ Icc 1 (P.k - 1), ((Nrm P l π : ℝ) : ℂ) * xEx P {l} π u / (u + (rho P π l : ℂ) + 1) := by
    rw [dA, ← mul_smul_comm, ← map_smul, ← mul_add, ← map_add]
    congr 2
    funext π
    rw [WB.wC_eq P hP π u hu]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
  rw [e]
  abel
end Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations
