-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.k2vM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:43:57.993482+00:00
-- url     : https://prove2.me/submissions/cc14b2ac-0ca6-4132-9c26-a8c7b656f750

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_19.hex_d2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_TransferStatement
import Definitions.hex_d0.hex_1a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_RightHolRightHolEq
import Definitions.hex_40.hex_e9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_IndicatorRholMem
import Theorems.hex_dd.hex_17.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_isGlRep_eOm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_8d.hex_77.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_rightHol_congr_on_omega
import Theorems.hex_52.hex_e3.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_rightHol_powerDet_diag
import Theorems.hex_9e.hex_3f.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_rightHol_powerDet_lower_eq_zero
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
noncomputable section
open Finset
open scoped ContDiff
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK
theorem _root_.solution (lam : Fin n → ℝ) (μ : Fin n → ℤ) (hμ : IsMu lam μ) :
    IsGlRep (eMM μ) ∧ (∀ a b, b < a → eMM μ a b (phiMM μ) = 0) ∧
      (∀ a, eMM μ a a (phiMM μ) = ((lam a + rho n a : ℝ) : ℂ) • phiMM μ) ∧
      genSub (eMM μ) (Submodule.span ℂ {phiMM μ}) = ⊤ := by
  have hgl : IsGlRep (eMM μ) := by
    intro a b c d
    refine LinearMap.ext fun v => Subtype.ext ?_
    have h := LinearMap.congr_fun (isGlRep_eOm (n := n) a b c d) (v : cOm n)
    split_ifs at h ⊢ <;> simpa [eMM, LinearMap.restrict_coe_apply] using h
  refine ⟨hgl, ?_, ?_, ?_⟩
  · intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    funext z
    show (OmegaP n).indicator (Rhol (Matrix.single a b 1) ((OmegaP n).indicator (PhiP μ))) z = 0
    by_cases hz : z ∈ OmegaP n
    · rw [Set.indicator_of_mem hz, rightHol_congr_on_omega (fun y hy => Set.indicator_of_mem hy _) hz]
      exact rightHol_powerDet_lower_eq_zero μ hab hz
    · exact Set.indicator_of_notMem hz _
  · intro a
    apply Subtype.ext
    apply Subtype.ext
    funext z
    show (OmegaP n).indicator (Rhol (Matrix.single a a 1) ((OmegaP n).indicator (PhiP μ))) z =
      ((lam a + rho n a : ℝ) : ℂ) * (OmegaP n).indicator (PhiP μ) z
    by_cases hz : z ∈ OmegaP n
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz,
        rightHol_congr_on_omega (fun y hy => Set.indicator_of_mem hy _) hz, rightHol_powerDet_diag μ a hz, ← hμ a]
      norm_cast
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, mul_zero]
  · have hGS : Submodule.span ℂ {phiMM μ} ≤ genSub (eMM μ) (Submodule.span ℂ {phiMM μ}) :=
      le_sInf fun T hT => hT.1
    have hGc : ∀ a b, ∀ v ∈ genSub (eMM μ) (Submodule.span ℂ {phiMM μ}),
        eMM μ a b v ∈ genSub (eMM μ) (Submodule.span ℂ {phiMM μ}) :=
      fun a b v hv => Submodule.mem_sInf.2 fun T hT => hT.2 a b v (Submodule.mem_sInf.1 hv T hT)
    have key : mmSub μ ≤ (genSub (eMM μ) (Submodule.span ℂ {phiMM μ})).map (mmSub μ).subtype := by
      apply sInf_le
      refine Set.mem_setOf.2 ⟨?_, ?_⟩
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        exact Submodule.mem_map.2 ⟨phiMM μ, hGS (Submodule.subset_span (Set.mem_singleton _)), rfl⟩
      · rintro a b _ ⟨y, hy, rfl⟩
        exact Submodule.mem_map.2 ⟨eMM μ a b y, hGc a b y hy, rfl⟩
    rw [eq_top_iff]
    intro v _
    obtain ⟨y, hy, hyv⟩ := Submodule.mem_map.1 (key v.2)
    rwa [← Subtype.ext hyv]
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK
