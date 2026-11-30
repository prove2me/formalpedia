-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DiracK.u_four
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:16:15.043579+00:00
-- url     : https://prove2.me/submissions/f8859c43-161c-46fe-a36d-9e2ab022ccb1

import Mathlib
import Definitions.hex_08.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LftMulRgt
import Definitions.hex_0a.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CliffordHighestWeightVector
import Theorems.hex_00.hex_30.Thm_GlobalTheory_CompanionTheory_DiracK_u_comm
import Theorems.hex_c3.hex_1b.Thm_GlobalTheory_CompanionTheory_DiracK_u_trace
import Theorems.hex_0a.hex_e5.Thm_GlobalTheory_CompanionTheory_DiracK_c_diag
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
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
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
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
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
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
open Matrix Finset
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DiracK
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
variable {n : ℕ} {A : Type} [Ring A] [Algebra ℂ A] (g : Fin n → Fin n → A)
variable {g}
variable (hg : ∀ a b d e, g a b * g d e + g d e * g a b = if a = e ∧ b = d then (2 : ℂ) • (1 : A) else 0)
include hg
namespace GlobalTheory.CompanionTheory.DiracK
theorem _root_.solution : (∑ a, ∑ b, uF g a b * uF g b a) + (∑ a, ∑ b, uF g a b * uF g b a) =
    (4 * (n : ℂ) ^ 3 - 2 * n) • (1 : A) := by
  set W := ∑ a, ∑ b, uF g a b * uF g b a with hW
  have hA : ∀ a, ∑ b, uF g a b * uF g b a = ∑ e, ∑ f, g a e * (uF g e f * g f a) := by
    intro a
    have hM : ∀ a b, (Matrix.of g * Matrix.of g) a b = uF g a b := fun a b => rfl
    have h1 : (Matrix.of g * Matrix.of g) * (Matrix.of g * Matrix.of g) =
        Matrix.of g * ((Matrix.of g * Matrix.of g) * Matrix.of g) := by
      simp only [Matrix.mul_assoc]
    have h2 := congrFun (congrFun h1 a) a
    rw [Matrix.mul_apply, Matrix.mul_apply] at h2
    simp only [hM] at h2
    rw [h2]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Matrix.mul_apply, Finset.mul_sum]
    simp only [hM, Matrix.of_apply]
  have hB : ∀ a e f, g a e * (uF g e f * g f a) =
      g a e * g f a * uF g e f + (2 : ℂ) • (g a e * g e a) - if e = a then (2 : ℂ) • (g a a * g f f) else 0 := by
    intro a e f
    have h1 := u_comm hg e f f a
    rw [if_pos rfl] at h1
    rw [eq_add_of_sub_eq' h1]
    by_cases h : e = a
    · subst h
      simp [mul_add, mul_sub, mul_assoc]
      abel
    · simp [h, mul_add, mul_sub, mul_assoc]
  have hC : ∀ e f, ∑ a, g a e * g f a = (n : ℂ) • (if e = f then (2 : ℂ) • (1 : A) else 0) - uF g f e := by
    intro e f
    have h1 : ∀ a, g a e * g f a = (if e = f then (2 : ℂ) • (1 : A) else 0) - g f a * g a e := by
      intro a
      have := hg a e f a
      simp only [true_and] at this
      exact eq_sub_of_add_eq this
    simp only [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ]
    rfl
  have t1 : ∑ a, ∑ e, ∑ f, g a e * g f a * uF g e f = (2 * (n : ℂ) ^ 3) • (1 : A) - W := by
    have e1 : ∑ a, ∑ e, ∑ f, g a e * g f a * uF g e f = ∑ e, ∑ f, (∑ a, g a e * g f a) * uF g e f := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.sum_mul]
    rw [e1]
    simp only [hC, sub_mul, Finset.sum_sub_distrib]
    have e2 : ∑ e, ∑ f, uF g f e * uF g e f = W := by
      rw [Finset.sum_comm]
    rw [e2]
    congr 1
    have e3 : ∀ e, ∑ f, (n : ℂ) • (if e = f then (2 : ℂ) • (1 : A) else 0) * uF g e f =
        ((n : ℂ) * 2) • uF g e e := by
      intro e
      simp [smul_smul, ite_mul]
    simp only [e3]
    rw [← Finset.smul_sum, u_trace hg, smul_smul]
    congr 1
    ring
  have t2 : ∑ a, ∑ e, ∑ f : Fin n, (2 : ℂ) • (g a e * g e a) = (2 * (n : ℂ) ^ 3) • (1 : A) := by
    have h1 : ∑ a, uF g a a = ∑ a, ∑ e, g a e * g e a := rfl
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
    simp only [← Finset.smul_sum]
    rw [← h1, u_trace hg]
    simp only [smul_smul]
    congr 1
    ring
  have t3 : ∑ a, ∑ e, ∑ f, (if e = a then (2 : ℂ) • (g a a * g f f) else 0) = (2 * (n : ℂ)) • (1 : A) := by
    have h1 : ∀ a, ∑ e, ∑ f, (if e = a then (2 : ℂ) • (g a a * g f f) else 0) =
        (2 : ℂ) • ∑ f, g a a * g f f := by
      intro a
      rw [Finset.sum_eq_single a]
      · simp [Finset.smul_sum]
      · intro b _ hb
        simp [hb]
      · simp
    simp only [h1]
    rw [← Finset.smul_sum, c_diag hg, smul_smul]
  have hT : W = ((2 * (n : ℂ) ^ 3) • (1 : A) - W) + (2 * (n : ℂ) ^ 3) • (1 : A) - (2 * (n : ℂ)) • (1 : A) := by
    rw [← t1, ← t2, ← t3, hW]
    simp only [hA, hB, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have : W + W = W + (((2 * (n : ℂ) ^ 3) • (1 : A) - W) + (2 * (n : ℂ) ^ 3) • (1 : A) - (2 * (n : ℂ)) • (1 : A)) := by
    nth_rewrite 2 [hT]
    rfl
  rw [this]
  module
end GlobalTheory.CompanionTheory.DiracK
