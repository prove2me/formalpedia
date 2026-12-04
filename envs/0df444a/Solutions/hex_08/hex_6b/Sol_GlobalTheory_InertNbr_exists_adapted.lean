-- Prove2me | solution 1 for GlobalTheory.InertNbr.exists_adapted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:19:00.013529+00:00
-- url     : https://prove2.me/submissions/b2462771-cea8-471a-8611-bf9f198840af

import Mathlib
import Definitions.hex_43.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneSubMemIdS
import Definitions.hex_8d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InTypeIsoSortedPos
import Definitions.hex_b9.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemIdSZpowIff
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_68.hex_15.Thm_Formalism_L2_Col_CoordAt_sub_mem
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_73.hex_24.Thm_Formalism_MainNotions_Gaps_LevGap_diagMap_apply
import Theorems.hex_c9.hex_52.Thm_Formalism_MainNotions_Gaps_LevGap_vecAt_same
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.diagMap_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.vecAt_same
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
open NumberField IsDedekindDomain Matrix Formalism.L2.Col GlobalTheory.InertNbr
open Formalism.L2.DIV (Pl kP St resS oToS idS cmpS)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.InertNbr
variable {R : Type} [CommRing R] {n : ℕ}
namespace GlobalTheory.InertNbr
theorem _root_.solution (S : Subring R) {ε : R} (hε : ε * ε = ε) (hεS : ε ∈ S) {u u' : Fin n → R} (hu : ∀ i, u' i * u i = 1)
    (b : GL (Fin n) R) (hb : ε • (b.1 - 1) = b.1 - 1)
    (hD : GlobalTheory.DivDual.Dv (fun z => ∀ i, z i ∈ S) (· ∈ S) ε u b.1) :
    ∃ k : GL (Fin n) R, (∀ i j, k.1 i j ∈ S) ∧ (∀ i j, (k⁻¹).1 i j ∈ S) ∧
      ∀ z : Fin n → R, (∀ i, ((b⁻¹).1 *ᵥ z) i ∈ S) ↔ ∀ i, (ε * u' i + (1 - ε)) * ((k⁻¹).1 *ᵥ z) i ∈ S := by
  classical
  obtain ⟨B, h1, h2, h3, h4⟩ := hD
  have h1ε : 1 - ε ∈ S := sub_mem (one_mem _) hεS
  set M : Matrix (Fin n) (Fin n) R := ε • B + (1 - ε) • (1 : Matrix (Fin n) (Fin n) R) with hM
  have hMv : ∀ z, M *ᵥ z = ε • B *ᵥ z + (1 - ε) • z := fun z => by
    rw [hM, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec]
  have hsingle : ∀ j i : Fin n, (Pi.single j 1 : Fin n → R) i ∈ S := fun j i => by
    rw [Pi.single_apply]; split_ifs
    · exact one_mem _
    · exact zero_mem _
  have mix : ∀ z w : Fin n → R, (∀ i, z i ∈ S) → (∀ i, w i ∈ S) → ∀ i, (ε • z + (1 - ε) • w) i ∈ S :=
    fun z w hz hw i => add_mem (mul_mem hεS (hz i)) (mul_mem h1ε (hw i))
  have e1 : ε * (1 - ε) = 0 := by rw [mul_sub, hε, mul_one, sub_self]
  have e2 : (1 - ε) * ε = 0 := by rw [mul_comm, e1]
  have e3 : (1 - ε) * (1 - ε) = 1 - ε := by linear_combination hε
  have hMmix : ∀ z w : Fin n → R, M *ᵥ (ε • z + (1 - ε) • w) = ε • B *ᵥ z + (1 - ε) • w := fun z w => by
    rw [hMv, mulVec_add, mulVec_smul, mulVec_smul]
    simp only [smul_add, smul_smul, hε, e1, e2, e3, zero_smul, add_zero, zero_add]
  have hMS : ∀ i j, M i j ∈ S := fun i j => by
    have := h1 _ (hsingle j) i
    rw [mulVec_single_one] at this
    exact add_mem this (mul_mem h1ε (by
      rw [Matrix.one_apply]; split_ifs
      · exact one_mem _
      · exact zero_mem _))
  choose c hc hce using fun j => h2 _ (hsingle j)
  set M' : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => (ε • c j + (1 - ε) • (Pi.single j 1 : Fin n → R)) i with hM'
  have hMM : M * M' = 1 := by
    ext i j
    have := congrFun (hMmix (c j) (Pi.single j 1)) i
    rw [← hce, ← add_smul, add_sub_cancel, one_smul] at this
    rw [Matrix.one_apply, ← Pi.single_apply (M := R) j 1 i, ← this]
    rfl
  have hMM' : M' * M = 1 := mul_eq_one_comm.1 hMM
  have hbv : ∀ z, b.1 *ᵥ z = ε • b.1 *ᵥ z + (1 - ε) • z := fun z => by
    have := congrArg (· *ᵥ z) hb
    simp only [smul_mulVec, sub_mulVec, one_mulVec] at this
    rw [sub_smul, one_smul, smul_sub] at *
    linear_combination (exp := 1) -this
  have hDw : ∀ z w : Fin n → R, ∀ i, (ε * u' i + (1 - ε)) * (ε • (fun i => u i * z i) + (1 - ε) • w) i =
      (ε • z + (1 - ε) • w) i := fun z w i => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (ε * ε * z i) * hu i + (z i - u' i * w i - u i * z i + w i) * hε
  refine ⟨⟨M, M', hMM, hMM'⟩, hMS, fun i j => mix _ _ (hc j) (hsingle j) i, fun z => ⟨fun hz i => ?_, fun hz i => ?_⟩⟩
  · obtain ⟨w, hw, e⟩ := h3 _ hz
    have ez : z = M *ᵥ (ε • (fun i => u i * w i) + (1 - ε) • ((b⁻¹).1 *ᵥ z)) := by
      rw [hMmix, ← e, ← hbv, mulVec_mulVec, Units.mul_inv, one_mulVec]
    show _ * (M' *ᵥ z) i ∈ S
    have : M' *ᵥ z = ε • (fun i => u i * w i) + (1 - ε) • ((b⁻¹).1 *ᵥ z) := by
      conv_lhs => rw [ez]
      rw [mulVec_mulVec, hMM', one_mulVec]
    rw [this, hDw]
    exact mix _ _ hw hz i
  · set w : Fin n → R := fun i => (ε * u' i + (1 - ε)) * (M' *ᵥ z) i with hw
    have hz' : ∀ i, w i ∈ S := hz
    obtain ⟨y, hy, e⟩ := h4 w hz'
    have e4 : M' *ᵥ z = ε • (fun i => u i * w i) + (1 - ε) • w := by
      funext i
      simp only [hw, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (-(ε * ε * (M' *ᵥ z) i)) * hu i + ((M' *ᵥ z) i * (u i + u' i - 2)) * hε
    have ez : z = b.1 *ᵥ (ε • y + (1 - ε) • w) := by
      rw [hbv, mulVec_add, mulVec_smul, mulVec_smul]
      simp only [smul_add, smul_smul, hε, e1, e2, e3, zero_smul, add_zero, zero_add]
      rw [e, ← hMmix, ← e4, mulVec_mulVec, hMM, one_mulVec]
    rw [ez, mulVec_mulVec, Units.inv_mul, one_mulVec]
    exact mix _ _ hy hz' i
end GlobalTheory.InertNbr
