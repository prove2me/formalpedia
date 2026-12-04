-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.D5.qQZeta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:13:23.293244+00:00
-- url     : https://prove2.me/submissions/685230f0-e268-4f1e-9fd2-4a4f85fc2c51

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_69.hex_df.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_kap_sc
import Theorems.hex_8c.hex_ac.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_fn_comm
import Theorems.hex_1f.hex_f5.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_lowering_constant_zeta_comm
import Theorems.hex_5d.hex_45.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_raising_constant_commute_zeta
import Theorems.hex_08.hex_3f.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_S21_commute_scalar
import Theorems.hex_fe.hex_c7.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_upper_sum_commute_scalar
import Theorems.hex_bf.hex_39.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_quartic_sum_commute_scalar
import Theorems.hex_f2.hex_96.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_commGroup_mul_eq_mul_mul_div
import Theorems.hex_c7.hex_98.Thm_Formalism_FourierDecayAlt_P_Fr5_fn_comm
import Theorems.hex_3a.hex_13.Thm_Formalism_FourierDecayAlt_P_Fr6_fn_comm
import Theorems.hex_d9.hex_9e.Thm_Formalism_FourierDecayAlt_P_Mx5_S21_commute_scalar
import Theorems.hex_cd.hex_2e.Thm_Formalism_FourierDecayAlt_P_Mx5_commGroup_mul_eq_mul_mul_div
import Theorems.hex_d1.hex_28.Thm_Formalism_FourierDecayAlt_P_Mx5_fn_comm
import Theorems.hex_15.hex_b8.Thm_Formalism_FourierDecayAlt_P_Mx5_kap_sc
import Theorems.hex_cd.hex_b9.Thm_Formalism_FourierDecayAlt_P_Mx5_lowering_constant_zeta_comm
import Theorems.hex_ae.hex_82.Thm_Formalism_FourierDecayAlt_P_Mx5_quartic_sum_commute_scalar
import Theorems.hex_71.hex_bb.Thm_Formalism_FourierDecayAlt_P_Mx5_raising_constant_commute_zeta
import Theorems.hex_8b.hex_d2.Thm_Formalism_FourierDecayAlt_P_Mx5_upper_sum_commute_scalar
import Theorems.hex_0a.hex_99.Thm_Formalism_FourierDecayAlt_P_Mx6_kap_sc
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
theorem _root_.solution : QQZeta := by
  intro P D _ Y
  have hgx : Commute (ggA P D * xA P D Y) (zA P D) := (fn_comm P D _ _ _ _).mul_left (kap_sc P D _ _)
  refine ⟨?_, ?_, ?_, hgx⟩
  · have h := commGroup_mul_eq_mul_mul_div 0 (ggA P D * xA P D Y) (weightedSumBis P D Y) 0 0 (l0A P D Y) (zA P D) (Commute.zero_left _) hgx
      (S21_commute_scalar P D Y _) (Commute.zero_left _) (Commute.zero_left _) (lowering_constant_zeta_comm P D Y)
    simpa [t21, t22] using h
  · have h := commGroup_mul_eq_mul_mul_div (ggiA P D * (kap P D fun π => wC P π Y)) (ggA P D * xA P D Y * m0A P D Y)
      (ggA P D * m0A P D Y * ggiA P D * weightedSumBis P D Y) (S12 P D Y) (ggiA P D * S4 P D Y) (l0A P D Y) (zA P D)
      ((fn_comm P D _ _ _ _).mul_left (kap_sc P D _ _)) (hgx.mul_left (raising_constant_commute_zeta P D Y))
      ((((fn_comm P D _ _ _ _).mul_left (raising_constant_commute_zeta P D Y)).mul_left (fn_comm P D _ _ _ _)).mul_left (S21_commute_scalar P D Y _))
      (upper_sum_commute_scalar P D Y _) ((fn_comm P D _ _ _ _).mul_left (quartic_sum_commute_scalar P D Y _)) (lowering_constant_zeta_comm P D Y)
    exact h
  · exact (hgx.mul_left (raising_constant_commute_zeta P D Y)).add_left (upper_sum_commute_scalar P D Y _)
end Formalism.FourierDecayAlt.P.MAx1.D5
