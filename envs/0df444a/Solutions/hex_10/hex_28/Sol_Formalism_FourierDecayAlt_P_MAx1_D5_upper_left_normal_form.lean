-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.D5.upper_left_normal_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:23:56.651171+00:00
-- url     : https://prove2.me/submissions/5b87362b-47e3-4036-9951-60c8014af716

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_58.hex_89.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_kap_add
import Theorems.hex_49.hex_fe.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_kap_smul
import Theorems.hex_9a.hex_41.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_x_sl
import Theorems.hex_d6.hex_33.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_upper_right_normal_form
import Theorems.hex_11.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_wC_id
import Theorems.hex_ac.hex_86.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_upper_sum_mul_inverse_sum
import Theorems.hex_7a.hex_ad.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_coordinate_commute_raising
import Theorems.hex_f1.hex_47.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_xA_ggi
import Theorems.hex_27.hex_9b.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_upper_sum_gamma_inv_comm
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_f2.hex_88.Thm_Formalism_FourierDecayAlt_P_Mx5_coordinate_commute_raising
import Theorems.hex_19.hex_aa.Thm_Formalism_FourierDecayAlt_P_Mx5_kap_add
import Theorems.hex_b8.hex_ec.Thm_Formalism_FourierDecayAlt_P_Mx5_kap_smul
import Theorems.hex_b9.hex_a7.Thm_Formalism_FourierDecayAlt_P_Mx5_upper_right_normal_form
import Theorems.hex_f6.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx5_upper_sum_gamma_inv_comm
import Theorems.hex_26.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx5_upper_sum_mul_inverse_sum
import Theorems.hex_3f.hex_c5.Thm_Formalism_FourierDecayAlt_P_Mx5_wC_id
import Theorems.hex_35.hex_68.Thm_Formalism_FourierDecayAlt_P_Mx5_xA_ggi
import Theorems.hex_4f.hex_a0.Thm_Formalism_FourierDecayAlt_P_Mx5_x_sl
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr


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
theorem _root_.solution (hP : P.OK)
    (hN : ∀ l ∈ Icc 1 (P.k - 1), star (SS P D l) * SS P D l = kap P D fun π => ((Nrm P l π : ℝ) : ℂ))
    (Y : ℂ) (hx : ∀ π, xC P π Y ≠ 0) (hx1 : ∀ π, xC P π (Y + 1) ≠ 0) :
    t11 P D Y = qC P Y • (ggiA P D * kap P D fun π => (xC P π (Y + 1))⁻¹) + t22 P D Y * mA P D Y * lA P D Y := by
  rw [← upper_right_normal_form P D Y hx, t11, t12, lA]
  set Sl := ∑ j ∈ Icc 1 (P.k - 1), (kap P D fun π => (Y + (rho P π j : ℂ))⁻¹) * SS P D j with hSl
  have e1 : ggA P D * xA P D Y * m0A P D Y * (ggiA P D * Sl) = ggA P D * m0A P D Y * ggiA P D * weightedSumBis P D Y := by
    rw [← x_sl P D Y hx, ← hSl]
    calc ggA P D * xA P D Y * m0A P D Y * (ggiA P D * Sl) = ggA P D * (xA P D Y * m0A P D Y) * (ggiA P D * Sl) := by
          simp only [mul_assoc]
      _ = ggA P D * (m0A P D Y * xA P D Y) * (ggiA P D * Sl) := by rw [coordinate_commute_raising]
      _ = ggA P D * m0A P D Y * (xA P D Y * ggiA P D) * Sl := by simp only [mul_assoc]
      _ = ggA P D * m0A P D Y * (ggiA P D * xA P D Y) * Sl := by rw [xA_ggi]
      _ = _ := by simp only [mul_assoc]
  have e2 : S12 P D Y * (ggiA P D * Sl) = ggiA P D * (S12 P D Y * Sl) := by
    rw [← mul_assoc, upper_sum_gamma_inv_comm, mul_assoc]
  have e4 : (kap P D fun π => wC P π Y) = qC P Y • (kap P D fun π => (xC P π (Y + 1))⁻¹) +
      kap P D fun π => ∑ l ∈ Icc 1 (P.k - 1),
        xEx P {l} π Y * ((Nrm P l π : ℝ) : ℂ) * (Y + (rho P π l : ℂ) + 1)⁻¹ := by
    rw [← kap_smul, ← kap_add]
    congr 1; funext π
    exact wC_id P hP π Y (hx1 π)
  rw [add_mul, mul_add, mul_add, e1, e2, upper_sum_mul_inverse_sum P D hN Y hx, e4, mul_add, mul_add, mul_smul_comm]
  abel
end Formalism.FourierDecayAlt.P.MAx1.D5
