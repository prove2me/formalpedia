-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.D5.leading_coeff_t11
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:05:35.556746+00:00
-- url     : https://prove2.me/submissions/6e966b5b-07a5-4a0c-bbbf-9608401ad0bb

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_f8.hex_5f.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_mul
import Theorems.hex_a3.hex_12.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_const_mul
import Theorems.hex_ce.hex_89.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_mul_const
import Theorems.hex_2e.hex_d4.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_lead_kap
import Theorems.hex_99.hex_1c.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_lead_xA
import Theorems.hex_57.hex_1e.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_leading_coeff_S21
import Theorems.hex_26.hex_16.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_leading_term_upper_sum
import Theorems.hex_84.hex_4d.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_leading_coeff_S4
import Theorems.hex_28.hex_fb.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_leading_coeff_l0
import Theorems.hex_7e.hex_0b.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_leading_term_lowering_constant
import Theorems.hex_5a.hex_b5.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_wq_deg
import Theorems.hex_dc.hex_72.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_lead_coef
import Theorems.hex_65.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_add
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_c1.hex_05.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_const_mul
import Theorems.hex_4d.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul
import Theorems.hex_d6.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul_const
import Theorems.hex_b2.hex_d9.Thm_Formalism_FourierDecayAlt_P_Mx5_lead_coef
import Theorems.hex_c5.hex_24.Thm_Formalism_FourierDecayAlt_P_Mx5_lead_kap
import Theorems.hex_16.hex_6f.Thm_Formalism_FourierDecayAlt_P_Mx5_lead_xA
import Theorems.hex_68.hex_af.Thm_Formalism_FourierDecayAlt_P_Mx5_leading_coeff_S21
import Theorems.hex_99.hex_64.Thm_Formalism_FourierDecayAlt_P_Mx5_leading_coeff_S4
import Theorems.hex_ed.hex_0b.Thm_Formalism_FourierDecayAlt_P_Mx5_leading_coeff_l0
import Theorems.hex_4f.hex_c5.Thm_Formalism_FourierDecayAlt_P_Mx5_leading_term_lowering_constant
import Theorems.hex_cb.hex_9b.Thm_Formalism_FourierDecayAlt_P_Mx5_leading_term_upper_sum
import Theorems.hex_b6.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_wq_deg
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_0d.hex_25.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_add
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_4f.hex_f2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_mul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_be.hex_ea.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_mul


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
theorem _root_.solution (hP : P.OK) : Lead (P.k + 1) (1 : A P D) (t11 P D) := by
  have hk := hP.k_pos
  have h1 : Lead (P.k + 1) (ggiA P D * (kap P D fun _ => -((P.T : ℂ) * P.T')))
      fun Y => ggiA P D * (kap P D fun π => wC P π Y) :=
    (lead_kap P D (P.k + 1) (fun π => wNum P π /ₘ coordinatePolynomial P π) _ (fun π => (wq_deg P hP π).1)
      (fun π => (wq_deg P hP π).2)).const_mul (ggiA P D)
  have h2 : Lead (P.k + 1) (ggA P D * 1 * -(zA P D * ggiA P D) * -(zbA P D * ggiA P D))
      fun Y => ggA P D * xA P D Y * m0A P D Y * l0A P D Y :=
    ((((lead_xA P D).const_mul (ggA P D)).mul (leading_term_lowering_constant P D)).mul (leading_coeff_l0 P D)).congr (by omega) rfl fun _ => rfl
  have h3 : Lead (P.k + 1) (0 : A P D) fun Y => ggA P D * m0A P D Y * ggiA P D * weightedSumBis P D Y :=
    ((((leading_term_lowering_constant P D).const_mul (ggA P D)).mul_const (ggiA P D)).mul (leading_coeff_S21 P D P.k (by omega))).congr
      (by omega) (mul_zero _) fun _ => rfl
  have h4 : Lead (P.k + 1) (0 : A P D) fun Y => S12 P D Y * l0A P D Y :=
    ((leading_term_upper_sum P D P.k (by omega)).mul (leading_coeff_l0 P D)).congr rfl (zero_mul _) fun _ => rfl
  have h5 : Lead (P.k + 1) (0 : A P D) fun Y => ggiA P D * S4 P D Y :=
    ((leading_coeff_S4 P D (P.k + 1) (by omega)).const_mul (ggiA P D)).congr rfl (mul_zero _) fun _ => rfl
  exact ((((h1.add h2).add h3).add h4).add h5).congr rfl
    (by rw [lead_coef, add_zero, add_zero, add_zero]) fun _ => rfl
end Formalism.FourierDecayAlt.P.MAx1.D5
