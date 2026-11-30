-- Prove2me | solution 1 for GlobalTheory.DetExpP.det_half_one_add_hypMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:15:31.885004+00:00
-- url     : https://prove2.me/submissions/384de0da-8468-484f-83be-fd4507d630d7

import Mathlib
import Definitions.hex_0f.hex_8b.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SingularValueFrame
import Definitions.hex_c4.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSvd
import Definitions.hex_33.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasDerivAtLogCosh
import Definitions.hex_52.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDerivedActionsTensorMembers
import Definitions.hex_98.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoshProductDet
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_cb.hex_d1.Thm_GlobalTheory_FockDecay_ct_mul_rectDiag
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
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
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAtInf
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAt_self
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAt
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAtInf_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open scoped Matrix
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.RealRankSubgroupMembership
open GlobalTheory GlobalTheory.DetExpP
namespace GlobalTheory.DetExpP
theorem _root_.solution (p q : ℕ) (t : ℕ → ℝ) (ht : ∀ i, min p q ≤ i → t i = 0) :
    ((2 : ℂ)⁻¹ • (1 + GlobalTheory.FockDecay.hypMat p q t 2)).det =
      (((∏ i ∈ Finset.range (min p q), Real.cosh (t i)) ^ 2 : ℝ) : ℂ) := by
  have hth : ∀ i, min p q ≤ i → Real.tanh (t i) = 0 := fun i hi => by simp [ht i hi]
  have hc : ∀ x : ℝ, Real.cosh x ^ 2 = (2 : ℝ)⁻¹ * (1 + Real.cosh (2 * x)) := fun x => by
    rw [Real.cosh_two_mul, Real.cosh_sq]; ring
  have hs : ∀ x : ℝ, Real.sinh x * Real.cosh x = (2 : ℝ)⁻¹ * Real.sinh (2 * x) := fun x => by
    rw [Real.sinh_two_mul]; ring
  have hct : ∀ x : ℝ, Real.tanh x * Real.cosh x ^ 2 = (2 : ℝ)⁻¹ * Real.sinh (2 * x) := fun x => by
    rw [Real.sinh_two_mul, Real.tanh_eq_sinh_div_cosh]
    have := (Real.cosh_pos x).ne'
    field_simp
  have hd : ∀ x : ℝ, Real.tanh x * (Real.sinh x * Real.cosh x) + 1 = (2 : ℝ)⁻¹ * (1 + Real.cosh (2 * x)) :=
    fun x => by
    rw [Real.tanh_eq_sinh_div_cosh, ← hc, Real.cosh_sq]
    have := (Real.cosh_pos x).ne'
    field_simp
  set A : Matrix (Fin p) (Fin p) ℂ := Matrix.diagonal fun i => ((Real.cosh (t i) ^ 2 : ℝ) : ℂ)
  set B : Matrix (Fin p) (Fin q) ℂ := GlobalTheory.FockDecay.rectDiag p q fun i => Real.sinh (t i) * Real.cosh (t i)
  set C : Matrix (Fin q) (Fin p) ℂ := (GlobalTheory.FockDecay.rectDiag p q fun i => Real.tanh (t i))ᴴ
  have hM : (2 : ℂ)⁻¹ • (1 + GlobalTheory.FockDecay.hypMat p q t 2) =
      Matrix.fromBlocks 1 0 C 1 * Matrix.fromBlocks A B 0 1 := by
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, GlobalTheory.FockDecay.hypMat, Matrix.fromBlocks_add,
      Matrix.fromBlocks_smul]
    simp only [Matrix.one_mul, add_zero, zero_add, Matrix.mul_one, Matrix.mul_zero]
    congr 1
    · ext i j
      simp only [A, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_apply]
      split_ifs with h
      · rw [hc]; push_cast; ring
      · simp
    · ext i j
      simp only [B, GlobalTheory.FockDecay.rectDiag, Matrix.smul_apply, Matrix.of_apply]
      split_ifs with h
      · rw [hs]; push_cast; ring
      · simp
    · ext i j
      simp only [C, A, GlobalTheory.FockDecay.rectDiag, Matrix.smul_apply, Matrix.of_apply,
        Matrix.conjTranspose_apply, Matrix.mul_diagonal]
      split_ifs with h
      · simp only [Complex.star_def, Complex.conj_ofReal, smul_eq_mul]
        rw [← Complex.ofReal_mul, hct, h]; push_cast; ring
      · simp
    · rw [GlobalTheory.FockDecay.ct_mul_rectDiag _ _ hth]
      ext i j
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_apply]
      split_ifs with h
      · have e := congrArg (fun r : ℝ => (r : ℂ)) (hd (t i))
        push_cast at e ⊢
        rw [smul_eq_mul]
        linear_combination (-1 : ℂ) * e
      · simp
  rw [hM, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
    Matrix.det_diagonal]
  simp only [Matrix.det_one, one_mul, mul_one]
  have key : ∏ i : Fin p, Real.cosh (t i) ^ 2 = (∏ i ∈ Finset.range (min p q), Real.cosh (t i)) ^ 2 := by
    rw [Finset.prod_pow, Fin.prod_univ_eq_prod_range (fun i => Real.cosh (t i)) p]
    congr 1
    symm
    apply Finset.prod_subset (Finset.range_mono (min_le_left p q))
    intro i hi hni
    simp only [Finset.mem_range, not_lt] at hi hni
    rw [ht i hni, Real.cosh_zero]
  rw [← key, Complex.ofReal_prod]
end GlobalTheory.DetExpP
