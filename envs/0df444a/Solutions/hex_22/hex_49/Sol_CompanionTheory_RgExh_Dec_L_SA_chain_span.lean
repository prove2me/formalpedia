-- Prove2me | solution 1 for CompanionTheory.RgExh.Dec.L.SA.chain_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:04:07.951155+00:00
-- url     : https://prove2.me/submissions/071af721-7128-4651-b547-206498c75d18

import Definitions.hex_00.hex_8d.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_DecayAssembly_Imports
import Definitions.hex_d5.hex_89.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_DecayAssembly_EnormAddSqLe
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
import Theorems.hex_7c.hex_18.Thm_CompanionTheory_RgExh_Dec_L_SA_absorb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_2c.hex_79.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_add
import Theorems.hex_2b.hex_57.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_smul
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
attribute [local simp] CompanionTheory.D.DSIC.lift_apply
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
noncomputable section
open Finset MeasureTheory Matrix
open scoped ENNReal InnerProductSpace
open CompanionTheory CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L CompanionTheory.RgExh.Dec.L.SA
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec ReciprocityTheory.ChartRestriction.DS
namespace CompanionTheory.RgExh.Dec.L.SA
theorem _root_.solution {n : ℕ} {ι : Type*} (G : ι → (Matrix (Fin n) (Fin n) ℂ → ℂ)) (ε : Fin n → Bool)
    (A : Matrix (Fin n) (Fin n) ℂ) (τ : S7.UJ ε → ℝ) (m : ℕ) (z : Fin m → ℂ)
    (hG : ∀ p, ChainQ ε (Submodule.span ℂ (Set.range G)) A τ m z (G p)) :
    ∀ f ∈ Submodule.span ℂ (Set.range G), ChainQ ε (Submodule.span ℂ (Set.range G)) A τ m z f := by
  classical
  set S := Submodule.span ℂ (Set.range G)
  intro f hf
  induction hf using Submodule.span_induction with
  | mem x hx => obtain ⟨p, rfl⟩ := hx; exact hG p
  | zero =>
    refine ⟨fun _ => 0, fun _ => S.zero_mem, rfl, fun k g t _ => ?_, ∅, by simp, fun x _ => by simp⟩
    simpa using hasDerivAt_const t (0 : ℂ)
  | add x y _ _ hx hy =>
    obtain ⟨F₁, h₁S, h₁l, h₁d, T₁, hT₁S, hT₁⟩ := hx
    obtain ⟨F₂, h₂S, h₂l, h₂d, T₂, hT₂S, hT₂⟩ := hy
    obtain ⟨T, hTS, hT⟩ := absorb S (T₁.disjSum T₂) (fun s => Sum.elim id id s)
      (fun s hs => by
        rcases s with s | s
        · exact hT₁S s (Finset.inl_mem_disjSum.mp hs)
        · exact hT₂S s (Finset.inr_mem_disjSum.mp hs)) 1 le_rfl
    refine ⟨F₁ + F₂, fun k => S.add_mem (h₁S k) (h₂S k), by rw [Pi.add_apply, h₁l, h₂l], fun k g t hg => ?_,
      T, hTS, fun x hx => ?_⟩
    · exact ((h₁d k g t hg).add (h₂d k g t hg)).congr_deriv (by simp only [Pi.add_apply]; ring)
    · have hK := hT (S7.toM (x : S7.UJ ε))
      rw [Finset.sum_disjSum] at hK
      simp only [Sum.elim_inl, Sum.elim_inr, id, pow_one] at hK
      have e1 := hT₁ x hx
      have e2 := hT₂ x hx
      have hp : 0 < Real.exp (-τ x) := Real.exp_pos _
      calc ‖(F₁ + F₂) 0 (S7.toM (x : S7.UJ ε))‖
          ≤ ‖F₁ 0 (S7.toM (x : S7.UJ ε))‖ + ‖F₂ 0 (S7.toM (x : S7.UJ ε))‖ := by
            rw [Pi.add_apply, Pi.add_apply]; exact norm_add_le _ _
        _ ≤ Real.exp (-τ x) * (∑ h ∈ T₁, ‖h (S7.toM (x : S7.UJ ε))‖ + ∑ h ∈ T₂, ‖h (S7.toM (x : S7.UJ ε))‖) := by
            rw [mul_add]; exact add_le_add e1 e2
        _ ≤ Real.exp (-τ x) * ∑ h ∈ T, ‖h (S7.toM (x : S7.UJ ε))‖ := mul_le_mul_of_nonneg_left hK hp.le
  | smul a x _ hx =>
    obtain ⟨F₁, h₁S, h₁l, h₁d, T₁, hT₁S, hT₁⟩ := hx
    obtain ⟨T, hTS, hT⟩ := absorb S T₁ (fun h => a • h) (fun h hh => S.smul_mem _ (hT₁S h hh)) 1 le_rfl
    refine ⟨a • F₁, fun k => S.smul_mem _ (h₁S k), by rw [Pi.smul_apply, h₁l], fun k g t hg => ?_,
      T, hTS, fun x hx => ?_⟩
    · exact ((h₁d k g t hg).const_mul a).congr_deriv (by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    · have hK := hT (S7.toM (x : S7.UJ ε))
      simp only [pow_one, Pi.smul_apply, smul_eq_mul, norm_mul] at hK
      have e1 := hT₁ x hx
      have hp : 0 < Real.exp (-τ x) := Real.exp_pos _
      calc ‖(a • F₁) 0 (S7.toM (x : S7.UJ ε))‖ = ‖a‖ * ‖F₁ 0 (S7.toM (x : S7.UJ ε))‖ := by
            rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, norm_mul]
        _ ≤ ‖a‖ * (Real.exp (-τ x) * ∑ h ∈ T₁, ‖h (S7.toM (x : S7.UJ ε))‖) :=
            mul_le_mul_of_nonneg_left e1 (norm_nonneg _)
        _ = Real.exp (-τ x) * ∑ h ∈ T₁, ‖a‖ * ‖h (S7.toM (x : S7.UJ ε))‖ := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ Real.exp (-τ x) * ∑ h ∈ T, ‖h (S7.toM (x : S7.UJ ε))‖ := mul_le_mul_of_nonneg_left hK hp.le
end CompanionTheory.RgExh.Dec.L.SA
