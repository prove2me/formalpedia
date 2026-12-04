-- Prove2me | solution 1 for GlobalTheory.AdaptedExists.hasSignature_complement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:03:01.214819+00:00
-- url     : https://prove2.me/submissions/fabcfbb9-fdb6-4997-af30-c13a6296ccd9

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameOfHasSignature
import Definitions.hex_87.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasSignatureComplement
import Theorems.hex_06.hex_59.Thm_GlobalTheory_AdaptedExists_gram_swap
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self
import Theorems.hex_93.hex_53.Thm_Formalism_UG_P_cT_conj_eq
import Theorems.hex_47.hex_46.Thm_Formalism_UG_P_signature_unique
import Theorems.hex_b8.hex_fa.Thm_GlobalTheory_AutInhab_hasSignature_of_frame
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.AutInhab
open GlobalTheory GlobalTheory.AdaptedExists
namespace GlobalTheory.AdaptedExists
theorem _root_.solution : ∀ (n m p q : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ] (J : Matrix (Fin n) (Fin n) ℂ) (T T' : Matrix (Fin n) κ ℂ) (B : Matrix (Fin n) (Fin m) ℂ), Jᴴ = J → Formalism.UG.HasSignature J p q → n = m + 2 * Fintype.card κ → Tᴴ * J * T = 0 → T'ᴴ * J * T' = 0 → Tᴴ * J * T' = 1 → Tᴴ * J * B = 0 → T'ᴴ * J * B = 0 → (Bᴴ * J * B).det ≠ 0 → Formalism.UG.HasSignature (Bᴴ * J * B) (p - Fintype.card κ) (q - Fintype.card κ) := by
  intro n m p q κ _ _ J T T' B hJ hs hn h1 h2 h3 h4 h5 h6
  have hG : (Bᴴ * J * B)ᴴ = Bᴴ * J * B := (gram_swap hJ B B).symm
  obtain ⟨ε, P, hP, hPG⟩ := exists_frame (G := Bᴴ * J * B)
    (by unfold Formalism.UG.IsHerm; rw [Formalism.UG.P.cT_conj_eq, hG]) (IsUnit.mk0 _ h6)
  have h3' : T'ᴴ * J * T = 1 := by rw [gram_swap hJ, h3, conjTranspose_one]
  have h4' : Bᴴ * J * T = 0 := by rw [gram_swap hJ, h4, conjTranspose_zero]
  have h5' : Bᴴ * J * T' = 0 := by rw [gram_swap hJ, h5, conjTranspose_zero]
  obtain ⟨f⟩ : Nonempty (Fin n ≃ (κ ⊕ κ) ⊕ Fin m) := Fintype.card_eq.1 (by simp; omega)
  set Q : Matrix (Fin n) ((κ ⊕ κ) ⊕ Fin m) ℂ :=
    fromCols (fromCols (T + (1 / 2 : ℂ) • T') (T - (1 / 2 : ℂ) • T')) (B * P) with hQ
  set δ : (κ ⊕ κ) ⊕ Fin m → Bool := Sum.elim (Sum.elim (fun _ => true) fun _ => false) ε with hδ
  have hQJ : Qᴴ * J * Q = fromBlocks (fromBlocks 1 0 0 (-1)) 0 0 (Formalism.REAL.Jm ε) := by
    rw [Matrix.mul_assoc] at h1 h2 h3 h4 h5 h3' h4' h5'
    have a1 : Tᴴ * (J * (B * P)) = 0 := by rw [← Matrix.mul_assoc J, ← Matrix.mul_assoc, h4, Matrix.zero_mul]
    have a2 : T'ᴴ * (J * (B * P)) = 0 := by rw [← Matrix.mul_assoc J, ← Matrix.mul_assoc, h5, Matrix.zero_mul]
    have a3 : Pᴴ * (Bᴴ * (J * (B * P))) = Formalism.REAL.Jm ε := by rw [← hPG]; simp only [Matrix.mul_assoc]
    simp only [hQ, conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.mul_assoc, mul_fromCols, fromRows_mul,
      conjTranspose_add, conjTranspose_sub, conjTranspose_smul, conjTranspose_mul, Matrix.mul_add, Matrix.mul_sub,
      Matrix.add_mul, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, h1, h2, h3, h3', h4', h5', a1, a2, a3]
    ext ((r | r) | r) ((s | s) | s) <;> simp [Matrix.one_apply] <;> split_ifs <;> norm_num
  have hF : (Q.submatrix id f)ᴴ * J * Q.submatrix id f = Formalism.REAL.Jm (δ ∘ f) := by
    have : (Q.submatrix id f)ᴴ * J * Q.submatrix id f = (Qᴴ * J * Q).submatrix f f := by
      ext r s; simp [Matrix.mul_apply]
    have hD : fromBlocks (fromBlocks 1 0 0 (-1)) 0 0 (Formalism.REAL.Jm ε) =
        diagonal fun a => if δ a = true then (1 : ℂ) else -1 := by
      ext ((r | r) | r) ((s | s) | s) <;> simp [hδ, Formalism.REAL.Jm, Matrix.one_apply, diagonal_apply]
      · split_ifs <;> simp
      · rfl
    rw [this, hQJ, hD, submatrix_diagonal_equiv]
    rfl
  have hU : IsUnit (Q.submatrix id f) :=
    IsUnit.of_mul_eq_one_right (Formalism.REAL.Jm (δ ∘ f) * ((Q.submatrix id f)ᴴ * J))
      (by rw [Matrix.mul_assoc, hF, Formalism.REAL.Jm_mul_self])
  obtain ⟨e1, e2⟩ := Formalism.UG.P.signature_unique _ J _ _ _ _ hs (hasSignature_of_frame hU hF)
  have hc : ∀ b : Bool, (univ.filter fun a => (δ ∘ f) a = b).card =
      (univ.filter fun a => ε a = b).card + Fintype.card κ := fun b => by
    rw [Finset.card_filter, Finset.card_filter]
    refine (Equiv.sum_comp f fun a => if δ a = b then 1 else 0).trans ?_
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    cases b <;> simp [hδ, add_comm]
  rw [e1, e2, hc, hc, Nat.add_sub_cancel, Nat.add_sub_cancel]
  exact hasSignature_of_frame hP hPG
end GlobalTheory.AdaptedExists
