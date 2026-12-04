-- Prove2me | solution 1 for PI.AprimeInfW.witt_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T11:59:41.641679+00:00
-- url     : https://prove2.me/submissions/627f291c-ee37-45b8-8765-cee57309fa4c

import Mathlib
import Definitions.hex_8e.hex_31.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_JacOneOfCharts
import Definitions.hex_f1.hex_97.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_SqChartCore
import Definitions.hex_5f.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_DetNZHolds
import Definitions.hex_07.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_FibInv
import Definitions.hex_99.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_WittNr
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.ptEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open Matrix
variable {A : Type} [CommRing A] (σ : A →+* A) {m M : Type} [Fintype m] [DecidableEq m] [Fintype M] [DecidableEq M]
namespace PI.AprimeInfW
theorem _root_.solution (hσ : ∀ x, σ (σ x) = x) (K : Matrix M M A) (hK : Formalism.UG.cT σ K = K) (Y : Matrix m M A)
    (Gi : Matrix m m A) (hGi1 : Gi * (Y.map σ * K * Yᵀ) = 1) (hGi2 : (Y.map σ * K * Yᵀ) * Gi = 1)
    (e : Matrix m m A) (he : Formalism.UG.cT σ e * (Y.map σ * K * Yᵀ) * e = Y.map σ * K * Yᵀ) :
    ∃ h h' : Matrix M M A, h * h' = 1 ∧ h' * h = 1 ∧ Formalism.UG.cT σ h * K * h = K ∧ Y * hᵀ = eᵀ * Y := by
  set Ys := Y.map σ with hYs
  set G := Ys * K * Yᵀ with hG
  have cT_add : ∀ {p q : Type} (P Q : Matrix p q A), Formalism.UG.cT σ (P + Q) = Formalism.UG.cT σ P + Formalism.UG.cT σ Q := by
    intro p q P Q; ext i j; simp [Formalism.UG.cT]
  have cT_sub : ∀ {p q : Type} (P Q : Matrix p q A), Formalism.UG.cT σ (P - Q) = Formalism.UG.cT σ P - Formalism.UG.cT σ Q := by
    intro p q P Q; ext i j; simp [Formalism.UG.cT]
  have cTYs : Formalism.UG.cT σ Ys = Yᵀ := by ext i j; simp [Formalism.UG.cT, hYs, hσ]
  have cTYt : Formalism.UG.cT σ Yᵀ = Ys := by ext i j; simp [Formalism.UG.cT, hYs]
  have hGh : Formalism.UG.cT σ G = G := by
    rw [hG, Formalism.UG.cT_mul, Formalism.UG.cT_mul, cTYt, hK, cTYs, Matrix.mul_assoc]
  have hGih : Formalism.UG.cT σ Gi = Gi := by
    have h1 : Formalism.UG.cT σ Gi * G = 1 := by
      rw [← hGh, ← Formalism.UG.cT_mul, hGi2, Formalism.UG.cT_one]
    calc Formalism.UG.cT σ Gi = Formalism.UG.cT σ Gi * (G * Gi) := by rw [hGi2, Matrix.mul_one]
      _ = Gi := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have hGiGx : ∀ x : Matrix m m A, Gi * (G * x) = x := fun x => by rw [← Matrix.mul_assoc, hGi1, Matrix.one_mul]

  set ei := Gi * Formalism.UG.cT σ e * G with hei
  have hei1 : ei * e = 1 := by
    rw [hei, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (Formalism.UG.cT σ e), he, hGi1]
  have hei2 : e * ei = 1 := mul_eq_one_comm.1 hei1

  have keyprod : ∀ C D : Matrix m m A, (Yᵀ * C * (Ys * K)) * (Yᵀ * D * (Ys * K)) = Yᵀ * (C * G * D) * (Ys * K) := by
    intro C D; simp only [hG, Matrix.mul_assoc]
  have E1 : ∀ C D : Matrix m m A, (1 + Yᵀ * C * (Ys * K)) * (1 + Yᵀ * D * (Ys * K)) =
      1 + Yᵀ * (C + D + C * G * D) * (Ys * K) := by
    intro C D
    rw [show Yᵀ * (C + D + C * G * D) * (Ys * K) = Yᵀ * C * (Ys * K) + Yᵀ * D * (Ys * K) +
        Yᵀ * (C * G * D) * (Ys * K) by simp only [Matrix.mul_add, Matrix.add_mul], ← keyprod]
    noncomm_ring
  have inner : ∀ x y : Matrix m m A, x * y = 1 →
      (x - 1) * Gi + (y - 1) * Gi + (x - 1) * Gi * G * ((y - 1) * Gi) = 0 := by
    intro x y hxy
    have h1 : (x - 1) * Gi * G * ((y - 1) * Gi) = (x - 1) * (y - 1) * Gi := by
      rw [Matrix.mul_assoc (x - 1) Gi G, hGi1, Matrix.mul_one, Matrix.mul_assoc]
    have h2 : (x - 1) * (y - 1) = x * y - x - y + 1 := by noncomm_ring
    rw [h1, h2, hxy]; noncomm_ring
  refine ⟨1 + Yᵀ * ((e - 1) * Gi) * (Ys * K), 1 + Yᵀ * ((ei - 1) * Gi) * (Ys * K), ?_, ?_, ?_, ?_⟩
  · rw [E1, inner e ei hei2]; simp
  · rw [E1, inner ei e hei1]; simp
  · have hcT : Formalism.UG.cT σ (1 + Yᵀ * ((e - 1) * Gi) * (Ys * K)) =
        1 + K * Yᵀ * (Gi * (Formalism.UG.cT σ e - 1)) * Ys := by
      rw [cT_add, Formalism.UG.cT_one]
      congr 1
      simp only [Formalism.UG.cT_mul, cT_sub, Formalism.UG.cT_one, hK, cTYs, cTYt, hGih, Matrix.mul_assoc]
    rw [hcT]
    have hin : (e - 1) * Gi + Gi * (Formalism.UG.cT σ e - 1) + Gi * (Formalism.UG.cT σ e - 1) * G * ((e - 1) * Gi) = 0 := by
      have h1 : Gi * (Formalism.UG.cT σ e - 1) * G * ((e - 1) * Gi) =
          Gi * (Formalism.UG.cT σ e * G * e) * Gi - Gi * Formalism.UG.cT σ e * (G * Gi) - Gi * (G * (e * Gi)) +
            Gi * (G * Gi) := by noncomm_ring
      rw [h1, he]
      simp only [hGi1, hGi2, hGiGx, Matrix.one_mul, Matrix.mul_one]
      noncomm_ring
    have expand : (1 + K * Yᵀ * (Gi * (Formalism.UG.cT σ e - 1)) * Ys) * K * (1 + Yᵀ * ((e - 1) * Gi) * (Ys * K)) =
        K + K * (Yᵀ * ((e - 1) * Gi + Gi * (Formalism.UG.cT σ e - 1) +
          Gi * (Formalism.UG.cT σ e - 1) * G * ((e - 1) * Gi)) * (Ys * K)) := by
      simp only [hG, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.one_mul, Matrix.mul_one]
      abel
    rw [expand, hin]; simp
  · have h1 : ((e - 1) * Gi * G)ᵀ = (e - 1)ᵀ := by rw [Matrix.mul_assoc, hGi1, Matrix.mul_one]
    calc Y * (1 + Yᵀ * ((e - 1) * Gi) * (Ys * K))ᵀ = Y + ((e - 1) * Gi * G)ᵀ * Y := by
          simp only [hG, Matrix.transpose_add, Matrix.transpose_one, Matrix.mul_add, Matrix.mul_one,
            Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = eᵀ * Y := by
          rw [h1, Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, Matrix.one_mul]; abel
end PI.AprimeInfW
