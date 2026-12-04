-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.mixed_relation_diagonal_four
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:43:12.108556+00:00
-- url     : https://prove2.me/submissions/897af3fd-6b80-4699-b484-65f7b7133cfd

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_69.hex_df.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_kap_sc
import Theorems.hex_26.hex_16.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_kap_mul
import Theorems.hex_26.hex_cd.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_kap_mul
import Theorems.hex_66.hex_4b.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_kap_sc
import Theorems.hex_9e.hex_a1.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_xC_ne
import Theorems.hex_ff.hex_9a.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_coordinate_shift_ne_zero
import Theorems.hex_1b.hex_b9.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_lc
import Theorems.hex_35.hex_1f.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_lc1
import Theorems.hex_d4.hex_37.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_gG__d437b8
import Theorems.hex_d4.hex_59.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_Gg
import Theorems.hex_58.hex_41.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_absSand
import Theorems.hex_bd.hex_07.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_kap_g__bd0712
import Theorems.hex_57.hex_47.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_kap_G
import Theorems.hex_aa.hex_10.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_relD4core
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_43.hex_1c.Thm_Formalism_FourierDecayAlt_P_Mx5_kap_mul
import Theorems.hex_15.hex_b8.Thm_Formalism_FourierDecayAlt_P_Mx5_kap_sc
import Theorems.hex_2b.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx6_Gg__2bb78f
import Theorems.hex_9f.hex_33.Thm_Formalism_FourierDecayAlt_P_Mx6_absSand
import Theorems.hex_cb.hex_ff.Thm_Formalism_FourierDecayAlt_P_Mx6_coordinate_shift_ne_zero
import Theorems.hex_98.hex_2a.Thm_Formalism_FourierDecayAlt_P_Mx6_gG
import Theorems.hex_cd.hex_91.Thm_Formalism_FourierDecayAlt_P_Mx6_kap_G
import Theorems.hex_63.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx6_kap_g__636104
import Theorems.hex_fb.hex_7f.Thm_Formalism_FourierDecayAlt_P_Mx6_kap_mul
import Theorems.hex_0a.hex_99.Thm_Formalism_FourierDecayAlt_P_Mx6_kap_sc
import Theorems.hex_e6.hex_68.Thm_Formalism_FourierDecayAlt_P_Mx6_lc
import Theorems.hex_a0.hex_60.Thm_Formalism_FourierDecayAlt_P_Mx6_lc1
import Theorems.hex_56.hex_77.Thm_Formalism_FourierDecayAlt_P_Mx6_relD4core
import Theorems.hex_70.hex_f0.Thm_Formalism_FourierDecayAlt_P_Mx6_xC_ne
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_a1.hex_14.Thm_Formalism_FourierDecayAlt_P_Mx7_kap_mul
import Theorems.hex_36.hex_b4.Thm_Formalism_FourierDecayAlt_P_Mx9_xC_ne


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
theorem _root_.solution (hN : SSNorm) (hM : SSMixed) (hS : NabSS) (hK : Curvature) (hP : P.OK)
    (u v : ℂ) (hu : Good P u) (hv : Good P v) :
    (u - v) • (t22 P D v * mt P D u * lA P D v * t22 P D u - t22 P D v * lA P D v * mt P D u * t22 P D u) =
      dA P D v * t22 P D u - t22 P D v * dA P D u := by
  have h := relD4core P D hN hM hS hK hP u v hu hv
  have e : (u - v) • (t22 P D v * mt P D u * lA P D v * t22 P D u - t22 P D v * lA P D v * mt P D u * t22 P D u) =
      t22 P D v * ((u - v) • (mt P D u * lA P D v - lA P D v * mt P D u)) * t22 P D u := by
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
  rw [e, h, t22, t22, xA, xA, absSand _ _ _ _ _ (gG P D) (Gg P D) (kap_sc P D _ _) (kap_sc P D _ _) (kap_sc P D _ _) (kap_sc P D _ _)]
  have e3 : dA P D v * (ggA P D * kap P D fun π => xC P π u) = kap P D fun π => qC P v * (xC P π (v + 1))⁻¹ * xC P π u := by
    rw [dA, smul_mul_assoc, mul_assoc, lc (kap_g P D _), lc1 (Gg P D), kap_mul, ← map_smul]
    congr 1
    funext π
    simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]; ring
  have e4 : (ggA P D * kap P D fun π => xC P π v) * dA P D u = kap P D fun π => xC P π v * (qC P u * (xC P π (u + 1))⁻¹) := by
    rw [dA, mul_smul_comm, mul_assoc, lc (kap_G P D _), lc1 (gG P D), kap_mul, ← map_smul]
    congr 1
    funext π
    simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]; ring
  rw [e3, e4, kap_mul, kap_mul, ← map_sub]
  congr 1
  funext π
  have h1 := xC_ne P hu π
  have h2 := xC_ne P hv π
  have h3 := coordinate_shift_ne_zero P hu π
  have h4 := coordinate_shift_ne_zero P hv π
  simp only [Pi.mul_apply, Pi.sub_apply, hh]
  field_simp
end Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations
