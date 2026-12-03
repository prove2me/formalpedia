-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.WeylSymmetry.startOK_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:07:27.852775+00:00
-- url     : https://prove2.me/submissions/e922540c-ad9f-476d-85e6-7d01a162a877

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_9d.hex_9c.Thm_Formalism_FourierDecayAlt_P_MAx1_hgi
import Theorems.hex_4f.hex_32.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_star_kap
import Theorems.hex_01.hex_cb.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_star_kap
import Theorems.hex_06.hex_02.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_kap_comm_sc
import Theorems.hex_90.hex_fb.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_kap_comm_kap
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_b9.hex_03.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_star_kap
import Theorems.hex_4c.hex_0f.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_fn_cancel
import Theorems.hex_60.hex_bf.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_coordinate_real
import Theorems.hex_9b.hex_c1.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_kap_comm_diag
import Theorems.hex_79.hex_ea.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_kap_comm_sc
import Theorems.hex_3d.hex_57.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_kap_comm_kap
import Theorems.hex_ca.hex_b3.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_star_kap
import Theorems.hex_99.hex_19.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_kappa_sign_coordinate
import Theorems.hex_d8.hex_ee.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_low_sum
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_e4.hex_9f.Thm_Formalism_FourierDecayAlt_P_Mx5_star_kap
import Theorems.hex_c5.hex_a3.Thm_Formalism_FourierDecayAlt_P_Mx6_star_kap
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_c0.hex_ca.Thm_Formalism_FourierDecayAlt_P_Mx7_kap_comm_kap
import Theorems.hex_28.hex_6a.Thm_Formalism_FourierDecayAlt_P_Mx7_kap_comm_sc
import Theorems.hex_de.hex_7e.Thm_Formalism_FourierDecayAlt_P_Mx7_star_kap
import Theorems.hex_85.hex_92.Thm_Formalism_FourierDecayAlt_P_Mx8_coordinate_real
import Theorems.hex_be.hex_33.Thm_Formalism_FourierDecayAlt_P_Mx8_fn_cancel
import Theorems.hex_32.hex_34.Thm_Formalism_FourierDecayAlt_P_Mx8_kap_comm_diag
import Theorems.hex_b6.hex_19.Thm_Formalism_FourierDecayAlt_P_Mx8_kap_comm_kap
import Theorems.hex_4a.hex_c9.Thm_Formalism_FourierDecayAlt_P_Mx8_kap_comm_sc
import Theorems.hex_8c.hex_ea.Thm_Formalism_FourierDecayAlt_P_Mx8_kappa_sign_coordinate
import Theorems.hex_52.hex_5b.Thm_Formalism_FourierDecayAlt_P_Mx8_low_sum
import Theorems.hex_80.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx8_star_kap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open  Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.W Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt Matrix Finset
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.WeylSymmetry
noncomputable section
namespace Formalism.FourierDecayAlt.P.MAx1.WeylSymmetry
theorem _root_.solution (hS : StartIsStart) (hT : T21Commute) (hSc : SSScalar) (hSh : SSShift) (hRho : RhoUp) :
    StartOK := by
  intro P D _ hP l L hL
  obtain ⟨hp, hpb, hc, hci, hcb, hcbi, hz, hzi, hzb, hzbi, hgg, hggi, hnab, hnabs, hTT⟩ := hL
  have hzf : ∀ g ∈ zfns L, ∃ w, g = sc P D w := by
    intro g hg
    simp only [zfns, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨D.zP, hz⟩
    · exact ⟨D.ziP, hzi⟩
    · exact ⟨D.zbP, hzb⟩
    · exact ⟨D.zbiP, hzbi⟩
    · exact ⟨D.ggP P.TT, hgg⟩
    · exact ⟨D.ggiP P.TT, hggi⟩
  refine ⟨hS P D hP l, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Y Y'
    show Commute (sgn P l • t21 P D Y) (sgn P l • t21 P D Y')
    exact ((hT P D hP Y Y').smul_left _).smul_right _
  · intro Y hY
    have hne : ∀ π, x0 P l π Y ≠ 0 := fun π =>
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (hY π)
    have h1 : ((fun π => x0 P l π Y) * fun π => (x0 P l π Y)⁻¹) = (1 : Ty P → ℂ) := by
      funext π; exact mul_inv_cancel₀ (hne π)
    have h2 : ((fun π => (x0 P l π Y)⁻¹) * fun π => x0 P l π Y) = (1 : Ty P → ℂ) := by
      funext π; exact inv_mul_cancel₀ (hne π)
    refine ⟨?_, ?_⟩
    · show (kap P D fun π => x0 P l π Y) * (kap P D fun π => (x0 P l π Y)⁻¹) = 1
      rw [← map_mul, h1, map_one]
    · show (kap P D fun π => (x0 P l π Y)⁻¹) * (kap P D fun π => x0 P l π Y) = 1
      rw [← map_mul, h2, map_one]
  · intro Y Y'
    exact kap_comm_kap P D _ _
  · intro Y g hg
    obtain ⟨w, rfl⟩ := hzf g hg
    exact kap_comm_sc P D _ w
  · intro Y
    rw [hnab]
    exact kap_comm_diag P D _ _
  · intro Y hY
    show star (kap P D fun π => x0 P l π Y) = kap P D fun π => x0 P l π Y
    rw [star_kap]
    congr 1
    funext π
    exact coordinate_real P D l π Y hY
  · intro Y g hg
    have h1 : Commute (zA P D) g := by
      rw [← hz]; exact L.fns_comm _ (Or.inr (by simp)) g (Or.inr hg)
    have h2 : Commute (zbiA P D) g := by
      rw [← hzbi]; exact L.fns_comm _ (Or.inr (by simp)) g (Or.inr hg)
    have h3 : Commute (∑ j ∈ Icc 1 (P.k - 1), (kap P D fun π => (Y + (rho P π j : ℂ))⁻¹) * SS P D j) g := by
      obtain ⟨w, hw⟩ := hzf g hg
      rw [hw]
      exact Commute.sum_left _ _ _ fun j _ => (kap_comm_sc P D _ w).mul_left (hSc P D j w)
    exact (h1.mul_left h2).mul_left h3
  · intro Y
    show sgn P l • (ggA P D * xA P D Y) = L.GG * kap P D (fun π => x0 P l π Y)
    rw [kappa_sign_coordinate, mul_smul_comm, hgg]
  · intro Y hY
    have hl0 : L.l0 Y = l0A P D Y := by simp only [LevelData.l0, l0A, hnab, hzb, hggi]
    have hcan := fn_cancel L
    have hgi := L.GG_GGi
    rw [hzb, hzi, hggi, hz, hzbi] at hcan
    rw [hgg, hggi] at hgi
    have hcx : ggA P D * xA P D Y = xA P D Y * ggA P D := (kap_comm_sc P D _ _).eq.symm
    show sgn P l • (ggA P D * xA P D Y * l0A P D Y + weightedSumBis P D Y) =
      L.GG * (kap P D fun π => x0 P l π Y) * (L.l0 Y + L.ζb * L.ζi * L.GGi * eeA P D Y)
    rw [hl0, kappa_sign_coordinate, hgg, hzb, hzi, hggi, ← low_sum hSh hRho P D Y hY, eeA, ← mul_assoc _ (zA P D * zbiA P D), hcan,
      mul_smul_comm, smul_mul_assoc, mul_add]
    congr 2
    rw [hcx, mul_assoc, ← mul_assoc (ggA P D), hgi, one_mul]
end Formalism.FourierDecayAlt.P.MAx1.WeylSymmetry
