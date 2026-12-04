-- Prove2me | solution 1 for CompanionTheory.D.gk.RF.real_parabolic_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:33:04.154695+00:00
-- url     : https://prove2.me/submissions/ebefe97a-b23b-4566-9979-33337013dfd6

import Definitions.hex_0b.hex_74.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_ShortIsot
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_f2.hex_73.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_RealParabolicDecomposition
import Theorems.hex_31.hex_6d.Thm_CompanionTheory_D_gk_RF_lowers_iff
import Theorems.hex_66.hex_57.Thm_CompanionTheory_D_gk_RF_Sc_mul
import Theorems.hex_e4.hex_6c.Thm_CompanionTheory_D_gk_RF_uMat_mul
import Theorems.hex_8f.hex_5b.Thm_CompanionTheory_D_gk_RF_uMat_mul_invF
import Theorems.hex_97.hex_cb.Thm_CompanionTheory_D_gk_RF_continuous_uMat
import Theorems.hex_b2.hex_ab.Thm_CompanionTheory_D_gk_RF_exists_isPr
import Theorems.hex_f3.hex_36.Thm_CompanionTheory_D_gk_RF_IsPr_entry
import Theorems.hex_c2.hex_5e.Thm_CompanionTheory_D_gk_RF_am_add
import Theorems.hex_60.hex_6f.Thm_CompanionTheory_D_gk_RF_am_mem
import Theorems.hex_95.hex_f2.Thm_CompanionTheory_D_gk_RF_am_sc
import Theorems.hex_bd.hex_c2.Thm_CompanionTheory_D_gk_RF_hf_uMatF
import Theorems.hex_80.hex_1b.Thm_CompanionTheory_D_gk_RF_norm_mulVec_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_33.Thm_Formalism_REAL_indefinite_unitary_ext
import Theorems.hex_c5.hex_28.Thm_Formalism_REAL_isClosedEmbeddingMatrix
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open Matrix Topology Filter
open scoped ComplexOrder
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.RF
open Formalism.MainNotions.S Formalism.REAL
variable {n : ℕ} {J : Matrix (Fin n) (Fin n) ℂ} {W : Submodule ℂ (Fin n → ℂ)}
namespace CompanionTheory.D.gk.RF
theorem _root_.solution : RealPar := by
  intro n ε W hW0 hW N hN
  have hmem : ∀ g, g ∈ N ↔ Sc (Jm ε) W 1 1 (uMat g) := fun g => by
    rw [← lowers_iff, ← SetLike.mem_coe, hN]; rfl
  obtain ⟨w₀, hw₀, hw0⟩ := (Submodule.ne_bot_iff W).1 hW0
  obtain ⟨p, hp⟩ := exists_isPr W
  let a : ℝ → UJ ε := fun t => indefiniteUnitaryMk ε _ (am_mem hW hp t)
  have hadd : ∀ s t, a (s + t) = a s * a t := fun s t => indefinite_unitary_ext (am_add hW hp s t)
  have ha0 : a 0 = 1 := indefinite_unitary_ext (by show am _ _ 0 = 1; simp [am])
  have hinv : ∀ t, (a t)⁻¹ = a (-t) := fun t => inv_eq_of_mul_eq_one_right (by rw [← hadd, add_neg_cancel, ha0])
  have hee : ∀ t : ℝ, ((Real.exp t : ℝ) : ℂ) * (Real.exp (-t) : ℝ) = 1 := fun t => by
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  have hne : ∀ g : UJ ε, uMat g⁻¹ *ᵥ w₀ ≠ 0 := fun g h => hw0 (by
    rw [← one_mulVec w₀, ← uMat_mul_invF g, ← mulVec_mulVec, h, mulVec_zero])
  have hamc : Continuous fun q : ℝ × Matrix (Fin n) (Fin n) ℂ => am (Jm ε) q.2 q.1 := by
    unfold am
    have c1 : Continuous fun q : ℝ × Matrix (Fin n) (Fin n) ℂ => ((Real.exp q.1 - 1 : ℝ) : ℂ) := by fun_prop
    have c2 : Continuous fun q : ℝ × Matrix (Fin n) (Fin n) ℂ => ((Real.exp (-q.1) - 1 : ℝ) : ℂ) := by fun_prop
    exact (continuous_const.add (c1.smul continuous_snd)).add
      (c2.smul ((continuous_const.matrix_mul continuous_snd).matrix_mul continuous_const))
  let S : UJ ε → ℝ := fun g => 1 + ∑ i, ∑ j, ‖uMat g i j‖
  have hS1 : ∀ g, 1 ≤ S g := fun g => le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hSc : Continuous fun g => Real.log (S g) :=
    (continuous_const.add (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (continuous_uMat.matrix_elem i j).norm)).log fun g => (one_pos.trans_le (hS1 g)).ne'
  refine ⟨a, fun g => -Real.log ‖uMat g⁻¹ *ᵥ w₀‖, ?_, hadd, fun t m hm => ?_, ?_, fun m hm g => ?_, fun t g => ?_,
    ⟨fun y => Real.log (S y) + Real.log (S y⁻¹), hSc.add (hSc.comp continuous_inv), fun x y => ?_⟩, fun U hU => ?_⟩
  · exact (isClosedEmbeddingMatrix n ε).1.isInducing.continuous_iff.2 (hamc.comp (continuous_id.prodMk continuous_const))
  · rw [hmem, hinv]
    have := ((am_sc hW hp t).mul hW ((hmem m).1 hm)).mul hW (am_sc hW hp (-t))
    rwa [mul_one, mul_one, neg_neg, hee, mul_comm, hee] at this
  · exact (((continuous_uMat.comp continuous_inv).matrix_mulVec continuous_const).norm.log
      fun g => norm_ne_zero_iff.2 (hne g)).neg
  · rw [_root_.mul_inv_rev, uMat_mul, ← mulVec_mulVec, ((hmem _).1 (N.inv_mem hm)).1 w₀ hw₀, one_smul]
  · rw [_root_.mul_inv_rev, uMat_mul, ← mulVec_mulVec, hinv]
    have : uMat (a (-t)) *ᵥ w₀ = ((Real.exp (-t) : ℝ) : ℂ) • w₀ := (am_sc hW hp (-t)).1 w₀ hw₀
    rw [this, mulVec_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.2 (hne g)), Real.log_exp]
    ring
  · have p1 := norm_pos_iff.2 (hne x)
    have p2 := norm_pos_iff.2 (hne (x * y))
    have e1 : uMat (x * y)⁻¹ *ᵥ w₀ = uMat y⁻¹ *ᵥ (uMat x⁻¹ *ᵥ w₀) := by
      rw [_root_.mul_inv_rev, uMat_mul, mulVec_mulVec]
    have e2 : uMat x⁻¹ *ᵥ w₀ = uMat y *ᵥ (uMat (x * y)⁻¹ *ᵥ w₀) := by
      rw [e1, mulVec_mulVec _ (uMat y), uMat_mul_invF, one_mulVec]
    have b1 : Real.log ‖uMat (x * y)⁻¹ *ᵥ w₀‖ ≤ Real.log (S y⁻¹) + Real.log ‖uMat x⁻¹ *ᵥ w₀‖ := by
      rw [← Real.log_mul (one_pos.trans_le (hS1 _)).ne' p1.ne']
      exact Real.log_le_log p2 (by rw [e1]; exact norm_mulVec_le _ _)
    have b2 : Real.log ‖uMat x⁻¹ *ᵥ w₀‖ ≤ Real.log (S y) + Real.log ‖uMat (x * y)⁻¹ *ᵥ w₀‖ := by
      rw [← Real.log_mul (one_pos.trans_le (hS1 _)).ne' p2.ne']
      exact Real.log_le_log p1 (by nth_rewrite 1 [e2]; exact norm_mulVec_le _ _)
    have c1 := Real.log_nonneg (hS1 y)
    have c2 := Real.log_nonneg (hS1 y⁻¹)
    rw [abs_le]
    constructor <;> linarith
  · rw [(isClosedEmbeddingMatrix n ε).1.isInducing.nhds_eq_comap, mem_comap] at hU
    obtain ⟨V, hV, hVU⟩ := hU
    have hK : IsCompact (Set.univ.pi fun _ : Fin n => Set.univ.pi fun _ : Fin n => Metric.closedBall (0 : ℂ) 1) :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
    have hev := hK.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (P := fun t q => am (Jm ε) (Matrix.of q) t ∈ V) fun q _ =>
        hamc.continuousAt (x := (0, Matrix.of q)) (by
          show V ∈ 𝓝 (am (Jm ε) (Matrix.of q) 0)
          simpa [am] using hV)
    obtain ⟨τ, hτ, hb⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨τ, hτ, fun t ht x => ?_⟩
    let W' : Submodule ℂ (Fin n → ℂ) := W.comap (Matrix.toLin' (uMat x))
    have hxx : ∀ z, uMat x *ᵥ (uMat x⁻¹ *ᵥ z) = z := fun z => by rw [mulVec_mulVec, uMat_mul_invF, one_mulVec]
    have hP' : ∀ z, z ∈ perp (Jm ε) W' ↔ uMat x *ᵥ z ∈ perp (Jm ε) W := fun z =>
      ⟨fun h w hw => by
        rw [← hxx w, hf_uMatF]
        exact h _ (show uMat x *ᵥ _ ∈ W by rwa [hxx]),
       fun h w hw => by rw [← hf_uMatF x]; exact h _ hw⟩
    have hW' : Isot (Jm ε) W' := fun z hz => (hP' z).2 (hW hz)
    obtain ⟨p', hp'⟩ := exists_isPr W'
    let a' : UJ ε := indefiniteUnitaryMk ε _ (am_mem hW' hp' t)
    have hs' : Sc (Jm ε) W' (Real.exp t) (Real.exp (-t)) (uMat a') := am_sc hW' hp' t
    have hs : Sc (Jm ε) W (Real.exp t) (Real.exp (-t)) (uMat (x * a' * x⁻¹)) := by
      have hv : ∀ z, uMat (x * a' * x⁻¹) *ᵥ z = uMat x *ᵥ (uMat a' *ᵥ (uMat x⁻¹ *ᵥ z)) := fun z => by
        rw [uMat_mul, uMat_mul, mulVec_mulVec, mulVec_mulVec]
      refine ⟨fun w hw => ?_, fun z hz => ?_, fun z => ?_⟩
      · rw [hv, hs'.1 _ (show uMat x *ᵥ _ ∈ W by rwa [hxx]), mulVec_smul, hxx]
      · have : uMat x *ᵥ _ ∈ W := hs'.2.1 (uMat x⁻¹ *ᵥ z) ((hP' _).2 (by rwa [hxx]))
        rwa [mulVec_sub, hxx, ← hv] at this
      · have := (hP' _).1 (hs'.2.2 (uMat x⁻¹ *ᵥ z))
        rwa [mulVec_sub, mulVec_smul, hxx, ← hv] at this
    refine ⟨x * a' * x⁻¹ * a (-t), (hmem _).2 ?_, ?_⟩
    · have := hs.mul hW (am_sc hW hp (-t))
      rwa [neg_neg, hee, mul_comm, hee] at this
    · rw [← hinv, inv_mul_cancel_right, show x⁻¹ * (x * a' * x⁻¹) * x = a' by group]
      exact hVU (hb (by simpa using ht) (fun i j => p' i j) fun i _ j _ => by simpa using hp'.entry i j)
end CompanionTheory.D.gk.RF
