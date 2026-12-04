-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:45:59.897218+00:00
-- url     : https://prove2.me/submissions/fee5e317-ce19-4cc7-a92a-ac95d18b5d52

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_66.hex_ee.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_GA_gauss_rtt
import Theorems.hex_db.hex_f0.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_lowering_relation_diagonal_left
import Theorems.hex_d8.hex_f9.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_lowering_relation_diagonal_right
import Theorems.hex_a4.hex_c2.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_commutator_l_sq
import Theorems.hex_09.hex_3d.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_mixed_relation_diagonal_four
import Theorems.hex_29.hex_d2.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_commutator_t22_m
import Theorems.hex_59.hex_af.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_commutator_d_m
import Theorems.hex_28.hex_0e.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_raising_relation_self
import Theorems.hex_ae.hex_15.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_nf21
import Theorems.hex_bd.hex_a1.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_nf12
import Theorems.hex_33.hex_d1.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_nf11
import Theorems.hex_07.hex_53.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_comm_tt
import Theorems.hex_be.hex_94.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_comm_dd
import Theorems.hex_b2.hex_a5.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_comm_dt
import Theorems.hex_53.hex_ee.Thm_Formalism_FourierDecayAlt_P_Mx6_GA_gauss_rtt
import Theorems.hex_92.hex_3e.Thm_Formalism_FourierDecayAlt_P_Mx6_comm_dd
import Theorems.hex_8d.hex_3e.Thm_Formalism_FourierDecayAlt_P_Mx6_comm_dt
import Theorems.hex_4c.hex_5a.Thm_Formalism_FourierDecayAlt_P_Mx6_comm_tt
import Theorems.hex_06.hex_6f.Thm_Formalism_FourierDecayAlt_P_Mx6_commutator_d_m
import Theorems.hex_bb.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_commutator_l_sq
import Theorems.hex_fd.hex_40.Thm_Formalism_FourierDecayAlt_P_Mx6_commutator_t22_m
import Theorems.hex_fc.hex_1f.Thm_Formalism_FourierDecayAlt_P_Mx6_lowering_relation_diagonal_left
import Theorems.hex_3a.hex_f0.Thm_Formalism_FourierDecayAlt_P_Mx6_lowering_relation_diagonal_right
import Theorems.hex_c1.hex_1c.Thm_Formalism_FourierDecayAlt_P_Mx6_mixed_relation_diagonal_four
import Theorems.hex_ef.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx6_nf11
import Theorems.hex_bd.hex_86.Thm_Formalism_FourierDecayAlt_P_Mx6_nf12
import Theorems.hex_cf.hex_a2.Thm_Formalism_FourierDecayAlt_P_Mx6_nf21
import Theorems.hex_ae.hex_6c.Thm_Formalism_FourierDecayAlt_P_Mx6_raising_relation_self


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
theorem _root_.solution (hN : SSNorm) (hC : SSComm) (hM : SSMixed) (hS : NabSS) (hK : Curvature) (hP : P.OK)
    (u v : ℂ) (hu : Good P u) (hv : Good P v) (h0 : u - v ≠ 0) (h1 : u - v ≠ 1) (h2 : u - v ≠ -1)
    (i j k l : Fin 2) :
    (u - v) • (QQr P D u i j * QQr P D v k l - QQr P D v k l * QQr P D u i j) =
      QQr P D u k j * QQr P D v i l - QQr P D v k j * QQr P D u i l := by
  have eU : ∀ {y : ℂ}, Good P y → QQr P D y =
      !![dA P D y + mt P D y * t22 P D y * lA P D y, mt P D y * t22 P D y; t22 P D y * lA P D y, t22 P D y] := fun {y} hy => by
    rw [QQr, nf11 P D hN hP hy, nf12 P D hy, nf21 P D hy]
  have e : v - u = -(u - v) := by ring
  rw [eU hu, eU hv]
  refine GA.gauss_rtt (u - v) h0 h1 h2 (t22 P D u) (t22 P D v) (dA P D u) (dA P D v) (lA P D u) (lA P D v) (mt P D u) (mt P D v)
    (comm_tt P D u v) (comm_dd P D u v) (comm_dt P D u v) (comm_dt P D v u)
    (lowering_relation_diagonal_left P D u v hu hv) ?_ (lowering_relation_diagonal_right P D u v hu hv) ?_ (commutator_t22_m P D u v hu hv) ?_ (commutator_d_m P D u v hu hv) ?_
    (commutator_l_sq P D hC hS hP u v hu hv) (raising_relation_self P D hC hS hP u v hu hv) (mixed_relation_diagonal_four P D hN hM hS hK hP u v hu hv) ?_ i j k l
  · have h := lowering_relation_diagonal_left P D v u hv hu
    rw [e] at h
    simp only [mul_sub, sub_mul, smul_sub, neg_smul] at h ⊢
    linear_combination (norm := module) (-1 : ℂ) • h
  · have h := lowering_relation_diagonal_right P D v u hv hu
    rw [e] at h
    simp only [mul_sub, sub_mul, smul_sub, neg_smul] at h ⊢
    linear_combination (norm := module) (-1 : ℂ) • h
  · have h := commutator_t22_m P D v u hv hu
    rw [e] at h
    simp only [mul_sub, sub_mul, smul_sub, neg_smul] at h ⊢
    linear_combination (norm := module) (-1 : ℂ) • h
  · have h := commutator_d_m P D v u hv hu
    rw [e] at h
    simp only [mul_sub, sub_mul, smul_sub, neg_smul] at h ⊢
    linear_combination (norm := module) (-1 : ℂ) • h
  · have h := mixed_relation_diagonal_four P D hN hM hS hK hP v u hv hu
    rw [e] at h
    simp only [mul_sub, sub_mul, smul_sub, neg_smul] at h ⊢
    linear_combination (norm := module) (-1 : ℂ) • h
end Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations
