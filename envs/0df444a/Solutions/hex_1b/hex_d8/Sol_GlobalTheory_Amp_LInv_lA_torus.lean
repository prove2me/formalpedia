-- Prove2me | solution 1 for GlobalTheory.Amp.LInv.lA_torus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:35:36.901664+00:00
-- url     : https://prove2.me/submissions/86ed8222-0ca9-4b83-ac93-dc29ed642b87

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_2f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHCParamOfSetup
import Definitions.hex_2e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MajorantFlagLengthsInvarianceTorusPositivity
import Theorems.hex_14.hex_4d.Thm_GlobalTheory_Amp_LInv_mEmb_mulVec_of_supp
import Theorems.hex_f0.hex_42.Thm_GlobalTheory_Amp_LInv_isUnit_det_mEmb
import Theorems.hex_02.hex_74.Thm_GlobalTheory_Amp_LInv_uEmb_diagonal
import Theorems.hex_a6.hex_37.Thm_GlobalTheory_Amp_LInv_norm_le_eucl
import Theorems.hex_2d.hex_52.Thm_GlobalTheory_Amp_LInv_eucl_single
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_cc.hex_60.Thm_GlobalTheory_Mom_LowVec_mem_flagSpan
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
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.LInv
open GlobalTheory.Mom.LowVec
variable {k r : ℕ}
namespace GlobalTheory.Amp.LInv
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) (a : Fin r → ℝ) (ha : ∀ b, 0 < a b)
    {m : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} (hm : IsUnit m.det) (b : Fin r) :
    lA k r z (uEmb k r (Matrix.diagonal fun b => (a b : ℂ)) * mEmb k r m) b.castSucc = (a b)⁻¹ := by
  set g := uEmb k r (Matrix.diagonal fun b => (a b : ℂ)) * mEmb k r m with hg
  obtain ⟨d, hd, hd0, hda⟩ := uEmb_diagonal (k := k) (fun b => (a b : ℂ))
    (fun b => Complex.ofReal_ne_zero.2 (ha b).ne')
  have hgu : IsUnit g.det := by
    rw [hg, Matrix.det_mul, hd, Matrix.det_diagonal]
    exact (isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => hd0 i)).mul (isUnit_det_mEmb hm)
  have key : ∀ w : Fin (2 * r + k + 1) → ℂ, (∀ i : Fin (2 * r + k + 1), r ≤ i.val → w i = 0) →
      g⁻¹ *ᵥ w = fun i => w i / d i := by
    intro w hw
    have hu : ∀ i : Fin (2 * r + k + 1), r ≤ i.val → (fun i => w i / d i) i = 0 := by
      intro i hi
      simp [hw i hi]
    have hgw : g *ᵥ (fun i => w i / d i) = w := by
      rw [hg, ← Matrix.mulVec_mulVec, mEmb_mulVec_of_supp m hu, hd]
      funext i
      rw [Matrix.mulVec_diagonal]
      show d i * (w i / d i) = w i
      rw [mul_div_assoc', mul_div_cancel_left₀ _ (hd0 i)]
    calc g⁻¹ *ᵥ w = g⁻¹ *ᵥ (g *ᵥ fun i => w i / d i) := by rw [hgw]
      _ = fun i => w i / d i := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul g hgu, Matrix.one_mulVec]
  have hbi : (Formalism.QuantumDeterminants.eI k r b).val = b.val := rfl
  have hf : Formalism.QuantumDeterminants.fvec k r z b.castSucc = Formalism.QuantumDeterminants.bvec (Formalism.QuantumDeterminants.eI k r b) := by
    unfold Formalism.QuantumDeterminants.fvec
    rw [dif_pos (show (Fin.castSucc b).val < r from b.isLt)]
    try rfl
  have hsupp : ∀ i : Fin (2 * r + k + 1), r ≤ i.val → Formalism.QuantumDeterminants.bvec (Formalism.QuantumDeterminants.eI k r b) i = 0 := by
    intro i hi
    rw [Formalism.QuantumDeterminants.bvec, Pi.single_eq_of_ne]
    intro h
    rw [h] at hi
    omega
  unfold Formalism.MainNotions.S.lA
  simp only [hf]
  apply IsLeast.csInf_eq
  constructor
  · rw [Set.mem_setOf_eq]
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    rw [sub_zero, key _ hsupp]
    have hs : (fun i => Formalism.QuantumDeterminants.bvec (Formalism.QuantumDeterminants.eI k r b) i / d i) =
        Pi.single (Formalism.QuantumDeterminants.eI k r b) ((a b : ℂ)⁻¹) := by
      funext i
      by_cases hi : i = Formalism.QuantumDeterminants.eI k r b
      · subst hi
        rw [Formalism.QuantumDeterminants.bvec, Pi.single_eq_same, Pi.single_eq_same, hda, one_div]
      · rw [Formalism.QuantumDeterminants.bvec, Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi, zero_div]
    rw [hs, eucl_single, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ha b)]
  · intro t ht
    rw [Set.mem_setOf_eq] at ht
    obtain ⟨y, hy, rfl⟩ := ht
    have hy' := (GlobalTheory.Mom.LowVec.mem_flagSpan).1 hy
    have hw : ∀ i : Fin (2 * r + k + 1), r ≤ i.val →
        (Formalism.QuantumDeterminants.bvec (Formalism.QuantumDeterminants.eI k r b) - y) i = 0 := by
      intro i hi
      rw [Pi.sub_apply, hy' i (by rw [Fin.coe_castSucc]; omega), hsupp i hi, sub_zero]
    rw [key _ hw]
    have h1 : (Formalism.QuantumDeterminants.bvec (Formalism.QuantumDeterminants.eI k r b) - y) (Formalism.QuantumDeterminants.eI k r b) = 1 := by
      rw [Pi.sub_apply, hy' _ (by rw [Fin.coe_castSucc]; exact le_of_eq hbi.symm), Formalism.QuantumDeterminants.bvec,
        Pi.single_eq_same, sub_zero]
    calc (a b)⁻¹ = ‖(Formalism.QuantumDeterminants.bvec (Formalism.QuantumDeterminants.eI k r b) - y) (Formalism.QuantumDeterminants.eI k r b) / d (Formalism.QuantumDeterminants.eI k r b)‖ := by
          rw [h1, hda, one_div, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ha b)]
      _ ≤ _ := norm_le_eucl (fun i => (Formalism.QuantumDeterminants.bvec (Formalism.QuantumDeterminants.eI k r b) - y) i / d i) (Formalism.QuantumDeterminants.eI k r b)
end GlobalTheory.Amp.LInv
