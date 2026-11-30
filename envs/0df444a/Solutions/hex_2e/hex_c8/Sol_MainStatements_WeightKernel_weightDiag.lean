-- Prove2me | solution 1 for MainStatements.WeightKernel.weightDiag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:39:57.97714+00:00
-- url     : https://prove2.me/submissions/2b28f8e1-9b30-4b57-874f-e95d07a5e4ae

import Definitions.hex_a5.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_ClosedGraph
import Definitions.hex_29.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_PWeightDiag
import Theorems.hex_4b.hex_4b.Thm_P2M_MainStatements_WeightKernel_PWeightDiag___smooth_66e188bb5656
import Theorems.hex_05.hex_44.Thm_P2M_MainStatements_WeightKernel_PWeightDiag___nonneg_67ab3c43948a
import Theorems.hex_8c.hex_0d.Thm_P2M_MainStatements_WeightKernel_PWeightDiag___one_c75523525a49
import Theorems.hex_89.hex_bc.Thm_P2M_MainStatements_WeightKernel_PWeightDiag___supp_6ec674bd935a
import Theorems.hex_1e.hex_bb.Thm_MainStatements_WeightKernel_PWeightDiag_N_smul
import Theorems.hex_67.hex_ae.Thm_MainStatements_WeightKernel_PWeightDiag_N_pos
import Theorems.hex_23.hex_1f.Thm_MainStatements_WeightKernel_PWeightDiag_single_mul_diag
import Theorems.hex_8c.hex_6e.Thm_MainStatements_WeightKernel_PWeightDiag_comm_diag
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_OpTrace_IsTraceClass_add
import Theorems.hex_e7.hex_e9.Thm_GlobalTheory_Orb_HasOrbInt_add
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


section
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary GlobalTheory.Orb Matrix
open scoped ContDiff ComplexConjugate Pointwise
noncomputable section
namespace MainStatements.WeightKernel.PWeightDiag
end MainStatements.WeightKernel.PWeightDiag
private theorem weightDiag_lemma {n : ℕ} (i : Fin n) : MainStatements.WeightKernel.PWeightDiag.N (single i i (1 : ℂ)) = 1 := by
  simp only [MainStatements.WeightKernel.PWeightDiag.N, Matrix.single_apply, ite_and]
  simp [apply_ite Complex.normSq]
private theorem weightDiag_lemma_2 {n : ℕ} (i : Fin n) (τ : Fin n → ℂ) :
    diagonal τ * single i i (1 : ℂ) = τ i • single i i 1 := by
  ext a b
  rw [Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  by_cases ha : a = i
  · subst ha
    rfl
  · have ha' : i ≠ a := fun h' => ha h'.symm
    simp [Matrix.single_apply, ha']
private theorem weightDiag_lemma_3 {n : ℕ} :
    Continuous (MainStatements.WeightKernel.PWeightDiag.N : Matrix (Fin n) (Fin n) ℂ → ℝ) := by
  unfold MainStatements.WeightKernel.PWeightDiag.N
  exact continuous_finset_sum _ (fun a _ => continuous_finset_sum _
    (fun b _ => Complex.continuous_normSq.comp (continuous_id.matrix_elem a b)))
private theorem weightDiag_lemma_4 {n : ℕ} (f : MainStatements.WeightKernel.Mx n → MainStatements.WeightKernel.Mx n) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun p : MainStatements.WeightKernel.Mx n × MainStatements.WeightKernel.Mx n =>
      MainStatements.WeightKernel.PWeightDiag.N (Matrix.of (f p.1) * Matrix.of p.2)) := by
  have hent : ∀ a b, ContDiff ℝ ∞
      (fun p : MainStatements.WeightKernel.Mx n × MainStatements.WeightKernel.Mx n => (Matrix.of (f p.1) * Matrix.of p.2) a b) := by
    intro a b
    simp only [Matrix.mul_apply, Matrix.of_apply]
    exact ContDiff.sum (fun c _ => (contDiff_pi.mp (contDiff_pi.mp (hf.comp contDiff_fst) a) c).mul
      (contDiff_pi.mp (contDiff_pi.mp contDiff_snd c) b))
  unfold MainStatements.WeightKernel.PWeightDiag.N
  simp only [Complex.normSq_eq_norm_sq]
  exact ContDiff.sum (fun a _ => ContDiff.sum (fun b _ => (contDiff_norm_sq ℝ).comp (hent a b)))
end
end

set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary GlobalTheory.Orb Matrix
open scoped ContDiff ComplexConjugate Pointwise
noncomputable section
open MainStatements.WeightKernel.PWeightDiag
namespace MainStatements.WeightKernel
theorem _root_.solution : Lagr → ShiftT → BoundT → WeightDiag := by
  intro hLagr hShift hBound H _ _ _ _ _ _ _ _ n ι J hU s l hl hs hprop
  obtain ⟨hdet, hce, hrange⟩ := hU
  obtain ⟨e, he, hel⟩ := hLagr n l hl
  have hinj : Function.Injective ι := by
    intro x y hxy
    apply hce.injective
    show (fun a b => ι x a b) = fun a b => ι y a b
    rw [hxy]
  have hJl : (diagonal l)ᴴ * J * diagonal l = J := (hrange _).mp ⟨s, hs⟩
  have hinv : ∀ x : H, ι x⁻¹ * ι x = 1 ∧ ι x * ι x⁻¹ = 1 := fun x =>
    ⟨by rw [← map_mul, inv_mul_cancel, map_one], by rw [← map_mul, mul_inv_cancel, map_one]⟩
  have hdiag : ∀ w ∈ cent s, ι w = diagonal (fun a => ι w a a) := by
    intro w hw
    apply comm_diag l hl
    have hc : s * w = w * s := (Subgroup.mem_centralizer_iff.mp hw) s (Set.mem_singleton s)
    rw [← hs, ← map_mul, ← map_mul, hc]
  have hleft : ∀ w ∈ cent s, ∀ i, single i i (1 : ℂ) * ι w = ι w i i • single i i 1 := by
    intro w hw i
    calc single i i (1 : ℂ) * ι w = single i i 1 * diagonal (fun a => ι w a a) := congrArg _ (hdiag w hw)
      _ = ι w i i • single i i 1 := single_mul_diag i _
  have hright : ∀ w ∈ cent s, ∀ i, ι w * single i i (1 : ℂ) = ι w i i • single i i 1 := by
    intro w hw i
    calc ι w * single i i (1 : ℂ) = diagonal (fun a => ι w a a) * single i i 1 :=
          congrArg (· * single i i (1 : ℂ)) (hdiag w hw)
      _ = ι w i i • single i i 1 := weightDiag_lemma_2 i _
  have hcomm : ∀ w ∈ cent s, ∀ i, ι w * single i i (1 : ℂ) = single i i 1 * ι w := by
    intro w hw i
    rw [hleft w hw i, hright w hw i]
  have hF : ∀ (x y : H) (i : Fin n), N (Matrix.of (e i (matCoord ι (x⁻¹ * s * x))) * Matrix.of (matCoord ι y))
      = N (ι x⁻¹ * single i i 1 * ι x * ι y) := by
    intro x y i
    have h1 := hel i (ι x) (ι x⁻¹) (hinv x).1 (hinv x).2
    have h2 : matCoord ι (x⁻¹ * s * x) = fun a b => (ι x⁻¹ * diagonal l * ι x) a b := by
      funext a b
      simp only [matCoord, map_mul, hs]
    rw [h2, h1]
    rfl
  have Fpos : ∀ (x y : H) (i : Fin n), 0 < N (ι x⁻¹ * single i i 1 * ι y) := by
    intro x y i
    apply N_pos
    intro h0
    have key : ι x * (ι x⁻¹ * single i i 1 * ι y) * ι y⁻¹ = single i i 1 := by
      simp only [Matrix.mul_assoc]
      rw [(hinv y).2, Matrix.mul_one, ← Matrix.mul_assoc, (hinv x).2, Matrix.one_mul]
    rw [h0, Matrix.mul_zero, Matrix.zero_mul] at key
    have := congrFun (congrFun key i) i
    simp at this
  have hk : ∀ (x w y : H), w ∈ cent s → ∀ i,
      ι x⁻¹ * single i i 1 * ι x * ι (x⁻¹ * w * y) = ι w i i • (ι x⁻¹ * single i i 1 * ι y) := by
    intro x w y hw i
    rw [map_mul, map_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (ι x) (ι x⁻¹), (hinv x).2, Matrix.one_mul,
      ← Matrix.mul_assoc (single i i (1 : ℂ)) (ι w), hleft w hw i, Matrix.smul_mul, Matrix.mul_smul]
  refine ⟨Bw l e, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · unfold Bw
    apply contDiff_prod
    intro i _
    exact θ_smooth.comp (weightDiag_lemma_4 (e i) (he i))
  · intro z
    exact Finset.prod_nonneg (fun i _ => θ_nonneg _)
  · simp only [Bw]
    apply Finset.prod_pos
    intro i _
    have h1 : matCoord ι s = matCoord ι ((1 : H)⁻¹ * s * 1) := by simp
    rw [h1, hF]
    simp only [inv_one, map_one, Matrix.one_mul, Matrix.mul_one]
    rw [weightDiag_lemma, θ_one]
    norm_num
  · intro z h z' h'
    obtain ⟨τ, hτJ, hτ⟩ := hShift n J l hl hJl
      (fun i => N (ι z⁻¹ * single i i 1 * ι h) / N (ι z'⁻¹ * single i i 1 * ι h'))
      (fun i => div_pos (Fpos _ _ _) (Fpos _ _ _))
    obtain ⟨t₀, ht₀⟩ := (hrange (diagonal τ)).mpr hτJ
    have ht₀c : t₀ ∈ cent s := by
      rw [Subgroup.mem_centralizer_iff]
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      apply hinj
      rw [map_mul, map_mul, ht₀, hs, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1
      funext a
      exact mul_comm _ _
    refine ⟨t₀, ht₀c, fun t ht => ?_⟩
    simp only [Bw]
    apply Finset.prod_congr rfl
    intro i hi
    have hi' : 1 < ‖l i‖ := (Finset.mem_filter.mp hi).2
    congr 1
    have hσ : ‖τ i‖ ^ 2 = N (ι z⁻¹ * single i i 1 * ι h) / N (ι z'⁻¹ * single i i 1 * ι h') := hτ i hi'
    have htt : ι (t * t₀) i i = ι t i i * τ i := by
      rw [map_mul, ht₀, hdiag t ht, Matrix.diagonal_mul_diagonal]
      simp
    rw [hF, hF, hk z t h ht i, hk z' (t * t₀) h' (mul_mem ht ht₀c) i, N_smul, N_smul, htt, norm_mul,
      mul_pow, hσ, mul_assoc (‖ι t i i‖ ^ 2), div_mul_cancel₀ _ (Fpos z' h' i).ne']
  · intro C₁ C₂ hC₁ hC₂
    obtain ⟨C, hC, hCp⟩ := hprop C₁ hC₁
    obtain ⟨C', hC', hC'p⟩ := hprop C₂ hC₂
    have hιc : Continuous (fun x : H => ι x) := hce.continuous
    have hFc : ∀ i, Continuous (fun p : H × H => N (ι p.1⁻¹ * single i i 1 * ι p.2)) := fun i =>
      weightDiag_lemma_3.comp (((hιc.comp continuous_fst.inv).matrix_mul continuous_const).matrix_mul
        (hιc.comp continuous_snd))
    have hGc : Continuous (fun p : H × H => ∑ i, (N (ι p.1⁻¹ * single i i 1 * ι p.2)
        + (N (ι p.1⁻¹ * single i i 1 * ι p.2))⁻¹)) :=
      continuous_finset_sum _ (fun i _ => (hFc i).add ((hFc i).inv₀ (fun p => (Fpos p.1 p.2 i).ne')))
    obtain ⟨M0, hM0⟩ := (hC.prod hC').exists_bound_of_continuousOn hGc.continuousOn
    obtain ⟨M, hM1, hbd⟩ : ∃ M : ℝ, 1 ≤ M ∧ ∀ a ∈ C, ∀ b ∈ C', ∀ i,
        N (ι a⁻¹ * single i i 1 * ι b) ≤ M ∧ M⁻¹ ≤ N (ι a⁻¹ * single i i 1 * ι b) := by
      refine ⟨max M0 1, le_max_right _ _, fun a ha b hb i => ?_⟩
      have hP := Fpos a b i
      have h1 := hM0 (a, b) ⟨ha, hb⟩
      have h2 : N (ι a⁻¹ * single i i 1 * ι b) + (N (ι a⁻¹ * single i i 1 * ι b))⁻¹
          ≤ ∑ j, (N (ι a⁻¹ * single j j 1 * ι b) + (N (ι a⁻¹ * single j j 1 * ι b))⁻¹) :=
        Finset.single_le_sum (f := fun j => N (ι a⁻¹ * single j j 1 * ι b) + (N (ι a⁻¹ * single j j 1 * ι b))⁻¹)
          (fun j _ => by have := Fpos a b j; positivity) (Finset.mem_univ i)
      have h3 : ∑ j, (N (ι a⁻¹ * single j j 1 * ι b) + (N (ι a⁻¹ * single j j 1 * ι b))⁻¹) ≤ max M0 1 :=
        (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ h1).trans (le_max_left _ _))
      have hinvpos : 0 < (N (ι a⁻¹ * single i i 1 * ι b))⁻¹ := inv_pos.mpr hP
      refine ⟨by linarith, ?_⟩
      exact inv_le_of_inv_le₀ hP (by linarith)
    have hMpos : 0 < M := by linarith
    obtain ⟨R, hR⟩ := hBound n J l hdet hl hJl (1 / (2 * M)) (2 * M) (by positivity)
    have hQ : IsCompact (Set.univ.pi fun _ : Fin n => Set.univ.pi fun _ : Fin n => Metric.closedBall (0 : ℂ) R) :=
      isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_closedBall 0 R))
    refine ⟨(fun q : H × H × H => q.1⁻¹ * q.2.1 * q.2.2) ''
      (C ×ˢ (matCoord ι ⁻¹' (Set.univ.pi fun _ : Fin n => Set.univ.pi fun _ : Fin n => Metric.closedBall (0 : ℂ) R)) ×ˢ C'),
      (hC.prod ((hce.isCompact_preimage hQ).prod hC')).image (by fun_prop), ?_⟩
    intro z k hz hzk hB
    obtain ⟨t, ht, htz⟩ := hCp z hz
    obtain ⟨t', ht', ht'z⟩ := hC'p (z * k) hzk
    have hu : t * t'⁻¹ ∈ cent s := mul_mem ht (inv_mem ht')
    simp only [Bw] at hB
    have hB' := Finset.prod_ne_zero_iff.mp hB
    have hX : ∀ i, ι z⁻¹ * single i i 1 * ι z * ι k
        = ι (t * t'⁻¹) i i • (ι (t * z)⁻¹ * single i i 1 * ι (t' * (z * k))) := by
      intro i
      have e1 : ι z⁻¹ = ι (t * z)⁻¹ * ι t := by
        rw [← map_mul, show (t * z)⁻¹ * t = z⁻¹ by group]
      have e2 : ι z * ι k = ι t'⁻¹ * ι (t' * (z * k)) := by
        rw [← map_mul, ← map_mul, show t'⁻¹ * (t' * (z * k)) = z * k by group]
      rw [Matrix.mul_assoc _ (ι z) (ι k), e2, e1, Matrix.mul_assoc (ι (t * z)⁻¹) (ι t), hcomm t ht i]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (ι t) (ι t'⁻¹), ← map_mul, ← Matrix.mul_assoc (single i i (1 : ℂ)) (ι (t * t'⁻¹)),
        hleft _ hu i, Matrix.smul_mul, Matrix.mul_smul]
    have hτb : ∀ i, 1 < ‖l i‖ → 1 / (2 * M) ≤ ‖ι (t * t'⁻¹) i i‖ ∧ ‖ι (t * t'⁻¹) i i‖ ≤ 2 * M := by
      intro i hi
      have hfi := hB' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      have hsup := θ_supp hfi
      rw [hF, hX i, N_smul] at hsup
      obtain ⟨hlo, hhi⟩ := hbd _ htz _ ht'z i
      have hP := Fpos (t * z) (t' * (z * k)) i
      have hx0 : 0 ≤ ‖ι (t * t'⁻¹) i i‖ := norm_nonneg _
      have a1 : 1 / 2 ≤ ‖ι (t * t'⁻¹) i i‖ ^ 2 * M :=
        le_trans hsup.1 (mul_le_mul_of_nonneg_left hlo (sq_nonneg _))
      have a2 : ‖ι (t * t'⁻¹) i i‖ ^ 2 ≤ 3 / 2 * M := by
        have h4 : ‖ι (t * t'⁻¹) i i‖ ^ 2 * M⁻¹ ≤ 3 / 2 :=
          le_trans (mul_le_mul_of_nonneg_left hhi (sq_nonneg _)) hsup.2
        have h5 := mul_le_mul_of_nonneg_right h4 hMpos.le
        rwa [mul_assoc, inv_mul_cancel₀ hMpos.ne', mul_one] at h5
      constructor
      · rw [div_le_iff₀ (by positivity)]
        by_contra hc
        push_neg at hc
        have h6 : ‖ι (t * t'⁻¹) i i‖ * M < 1 / 2 := by linarith
        have h7 : ‖ι (t * t'⁻¹) i i‖ < 1 / 2 := by nlinarith
        nlinarith
      · by_contra hc
        push_neg at hc
        have h8 : 2 * M * (2 * M) < ‖ι (t * t'⁻¹) i i‖ * ‖ι (t * t'⁻¹) i i‖ :=
          mul_self_lt_mul_self (by positivity) hc
        nlinarith
    have hJu : (diagonal fun a => ι (t * t'⁻¹) a a)ᴴ * J * diagonal (fun a => ι (t * t'⁻¹) a a) = J := by
      rw [← hdiag _ hu]
      exact (hrange _).mp ⟨_, rfl⟩
    have hRu := hR (fun a => ι (t * t'⁻¹) a a) hJu hτb
    refine ⟨(t * z, t * t'⁻¹, t' * (z * k)), ⟨htz, ?_, ht'z⟩, ?_⟩
    · simp only [Set.mem_preimage, Set.mem_univ_pi, Metric.mem_closedBall, dist_zero_right]
      intro a b
      show ‖ι (t * t'⁻¹) a b‖ ≤ R
      by_cases hab : a = b
      · subst hab
        exact hRu a
      · rw [hdiag _ hu, Matrix.diagonal_apply_ne _ hab, norm_zero]
        exact (norm_nonneg _).trans (hRu a)
    · show (t * z)⁻¹ * (t * t'⁻¹) * (t' * (z * k)) = k
      group
end MainStatements.WeightKernel
