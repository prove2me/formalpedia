-- Prove2me | solution 1 for GlobalTheory.PtEx.exists_lieN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T22:22:19.361695+00:00
-- url     : https://prove2.me/submissions/68b0afb8-56b2-4455-bb48-96a80fb281a2

import Mathlib
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Definitions.hex_81.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColReduced
import Definitions.hex_6e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetNeZeroOfSignature
import Theorems.hex_94.hex_12.Thm_GlobalTheory_PtEx_cT_cT
import Theorems.hex_b0.hex_7c.Thm_GlobalTheory_PtEx_cT_add
import Theorems.hex_b1.hex_f3.Thm_GlobalTheory_PtEx_det_cT
import Theorems.hex_56.hex_b2.Thm_GlobalTheory_PtEx_TF_mul_strict
import Theorems.hex_02.hex_21.Thm_GlobalTheory_PtEx_det_gram_ne_zero
import Theorems.hex_18.hex_b8.Thm_GlobalTheory_PtEx_mem_spanX_of_perp
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_2e.hex_e5.Thm_GlobalTheory_IntTerm_Transp_symm
import Theorems.hex_6d.hex_93.Thm_GlobalTheory_IntTerm_Transp_trans
import Theorems.hex_4f.hex_f1.Thm_GlobalTheory_IntTerm_cT_mul
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_79.hex_49.Thm_GlobalTheory_SgGlob_ModFam_Nt_zero
import Theorems.hex_01.hex_98.Thm_GlobalTheory_SgGlob_ModFam_coe_LaSub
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
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.SgGlob.ModFam.Nt_zero
attribute [local simp] GlobalTheory.SgGlob.ModFam.coe_LaSub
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.IntTerm
open GlobalTheory GlobalTheory.PtEx
variable {E : Type} [Field E]
variable {σ : E →+* E} {n r : ℕ} {J : Matrix (Fin n) (Fin n) E} {T T' : E}
  {P P' : Matrix (Fin n) (Fin (r + 1)) E} {Z A A' : Matrix (Fin (r + 1)) (Fin (r + 1)) E}
namespace GlobalTheory.PtEx
theorem _root_.solution (hσ : ∀ x, σ (σ x) = x) (hJ : cT σ J = J) (hP : IsFrame σ J T P) (hP' : IsFrame σ J T' P')
    (eZ : Z = pairM σ J P' P) (hZ : Z.det ≠ 0) (hG : Gq σ T T' Z ≠ 0)
    (hA : IsStrict A) (hA' : IsStrict A') (h : cT σ A * Z + Z * A' = 0) :
    ∃ Y, LieN σ J P Y A ∧ LieN σ J P' Y A' := by
  have h' : cT σ A' * cT σ Z + cT σ Z * A = 0 := by
    have := congrArg (cT σ) h
    rw [cT_add, _root_.GlobalTheory.IntTerm.cT_mul, _root_.GlobalTheory.IntTerm.cT_mul, cT_cT hσ] at this
    exact (add_comm _ _).trans <| this.trans (by ext; simp [cT])
  have eZ' : cT σ Z = pairM σ J P P' := by
    rw [eZ, pairM, pairM, _root_.GlobalTheory.IntTerm.cT_mul, _root_.GlobalTheory.IntTerm.cT_mul, cT_cT hσ, hJ, Matrix.mul_assoc]
  set Q := Matrix.fromCols P P' with hQ
  set B := Matrix.fromBlocks A 0 0 A' with hB
  set Γ := Matrix.fromBlocks (TF r T) Z (cT σ Z) (TF r T') with hΓ
  have hu : IsUnit Γ.det := (det_gram_ne_zero hZ hG).isUnit
  have cQ : cT σ Q = Matrix.fromRows (cT σ P) (cT σ P') := by
    ext (i | i) j <;> rfl
  have cB : cT σ B = Matrix.fromBlocks (cT σ A) 0 0 (cT σ A') := by
    ext (i | i) (j | j) <;> simp [hB, cT]
  have g : cT σ Q * J * Q = Γ := by
    rw [cQ, Matrix.fromRows_mul, hQ, Matrix.fromRows_mul_fromCols, hΓ, eZ', eZ, ← hP.2, ← hP'.2]
    rfl
  have cΓ : cT σ Γ = Γ := by rw [← g, _root_.GlobalTheory.IntTerm.cT_mul, _root_.GlobalTheory.IntTerm.cT_mul, cT_cT hσ, hJ, Matrix.mul_assoc]
  have cΓi : cT σ Γ⁻¹ = Γ⁻¹ := by
    refine (Matrix.inv_eq_left_inv ?_).symm
    conv_lhs => enter [2]; rw [← cΓ]
    rw [← _root_.GlobalTheory.IntTerm.cT_mul, Matrix.mul_nonsing_inv _ hu]
    ext i j
    simp [cT, Matrix.one_apply, eq_comm]
  have sk : cT σ B * Γ + Γ * B = 0 := by
    rw [cB, hΓ, hB, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
    simp [TF_mul_strict hA (σ := σ), TF_mul_strict hA' (σ := σ), h, h']
  have sk' : Γ⁻¹ * cT σ B + B * Γ⁻¹ = 0 := by
    have := congrArg (fun M => Γ⁻¹ * M * Γ⁻¹) sk
    simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu,
      Matrix.nonsing_inv_mul_cancel_left _ _ hu, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul] using this
  set Y := Q * B * Γ⁻¹ * (cT σ Q * J) with hY
  have y1 : cT σ Y * J + J * Y = 0 := by
    have := congrArg (fun M => J * Q * M * (cT σ Q * J)) sk'
    simp only [hY, _root_.GlobalTheory.IntTerm.cT_mul, cT_cT hσ, hJ, cΓi]
    simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_zero, Matrix.zero_mul] using this
  have y2 : Matrix.fromCols (Y * P) (Y * P') = Matrix.fromCols (P * A) (P' * A') := by
    rw [← Matrix.mul_fromCols, ← hQ, hY, Matrix.mul_assoc, g, Matrix.nonsing_inv_mul_cancel_right _ _ hu, hQ, hB,
      Matrix.fromCols_mul_fromBlocks]
    simp
  have y3 (x : Fin n → E) : ∃ c c', Y *ᵥ x = P *ᵥ (A *ᵥ c) + P' *ᵥ (A' *ᵥ c') ∧
      TF r T *ᵥ c + Z *ᵥ c' = (cT σ P * J) *ᵥ x ∧ TF r T' *ᵥ c' + cT σ Z *ᵥ c = (cT σ P' * J) *ᵥ x := by
    obtain ⟨v, hv⟩ : ∃ v, v = Γ⁻¹ *ᵥ ((cT σ Q * J) *ᵥ x) := ⟨_, rfl⟩
    have e : Γ *ᵥ v = (cT σ Q * J) *ᵥ x := by
      rw [hv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
    rw [hΓ, Matrix.fromBlocks_mulVec, cQ, Matrix.fromRows_mul, Matrix.fromRows_mulVec] at e
    refine ⟨v ∘ Sum.inl, v ∘ Sum.inr, ?_, funext fun i => congrFun e (Sum.inl i),
      (add_comm _ _).trans (funext fun i => congrFun e (Sum.inr i))⟩
    rw [hY, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hv, ← Matrix.mulVec_mulVec, hB,
      Matrix.fromBlocks_mulVec, hQ, Matrix.fromCols_mulVec_sumElim]
    simp
  obtain ⟨y4, y5⟩ := Matrix.fromCols_ext_iff .. |>.1 y2
  refine ⟨Y, ⟨y1, hA, y4, fun x hx => ?_⟩, y1, hA', y5, fun x hx => ?_⟩
  · obtain ⟨c, c', e1, e2, -⟩ := y3 x
    rw [e1]
    exact mem_spanX_of_perp hZ hA h hx e2
  · obtain ⟨c, c', e1, -, e2⟩ := y3 x
    rw [e1, add_comm]
    refine mem_spanX_of_perp (by rw [det_cT]; simpa using hZ) hA' ?_ hx e2
    exact h'
end GlobalTheory.PtEx
