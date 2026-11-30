-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.data_equiv_derived
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:19:51.950649+00:00
-- url     : https://prove2.me/submissions/cf45826b-7387-45f3-8e20-c18feb514582

import Definitions.hex_36.hex_9d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfChar
import Definitions.hex_eb.hex_77.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigLamEquivData
import Definitions.hex_ff.hex_4d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfCharDataA
import Definitions.hex_0c.hex_26.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfCharData
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_37.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_ICD_ext_apply__14f5fa256d76
import Theorems.hex_f2.hex_e8.Thm_ReciprocityTheory_ChartRestriction_DS_ICD_ext_inj
import Theorems.hex_e2.hex_3b.Thm_ReciprocityTheory_ChartRestriction_DS_ICD_ext_intertw
import Theorems.hex_75.hex_36.Thm_ReciprocityTheory_ChartRestriction_DS_ICD_ext_mem
import Theorems.hex_f3.hex_35.Thm_ReciprocityTheory_ChartRestriction_DS_ICD_gen_le
import Theorems.hex_a2.hex_3a.Thm_ReciprocityTheory_ChartRestriction_DS_ICD_gen_stable
import Theorems.hex_bd.hex_18.Thm_ReciprocityTheory_ChartRestriction_DS_ICD_ktype_map
import Theorems.hex_1b.hex_ef.Thm_ReciprocityTheory_ChartRestriction_DS_ICD_le_gen
import Theorems.hex_72.hex_f1.Thm_ReciprocityTheory_ChartRestriction_DS_ICD_map_E
import Theorems.hex_74.hex_f8.Thm_ReciprocityTheory_ChartRestriction_DS_ICD_mem_closGen
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_DS_UnitaryGroupOfForm_mem_closGen
import Theorems.hex_36.hex_e3.Thm_ReciprocityTheory_ChartRestriction_DS_closGen_stable
import Theorems.hex_1b.hex_3a.Thm_ReciprocityTheory_ChartRestriction_DS_data_isKTypeOf
import Theorems.hex_bc.hex_57.Thm_ReciprocityTheory_ChartRestriction_DS_data_lowK_eq
import Theorems.hex_be.hex_95.Thm_ReciprocityTheory_ChartRestriction_DS_smd_inUJ_of_Kset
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
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {ε : Fin n → Bool} {lam : Fin n → ℝ}
  {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  {σ₁ : Matrix (Fin n) (Fin n) ℂ → (H₁ →L[ℂ] H₁)} {D₁ : Submodule ℂ H₁}
  {E₁ : Fin n → Fin n → Module.End ℂ D₁} {V₁ : Submodule ℂ D₁}
  {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  {σ₂ : Matrix (Fin n) (Fin n) ℂ → (H₂ →L[ℂ] H₂)} {D₂ : Submodule ℂ H₂}
  {E₂ : Fin n → Fin n → Module.End ℂ D₂} {V₂ : Submodule ℂ D₂}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (hgap : StdGap ε lam)
    (hσ₁ : IsURepOn (UJset ε) σ₁) (hD₁ : IsDerivedOn ε σ₁ D₁ E₁) (hV₁ : IsKIrrHW ε E₁ (lowK ε lam) V₁)
    (hc₁ : ∀ v ∈ V₁, casimir E₁ v = (casVal lam : ℂ) • v)
    (hVK₁ : ∀ k ∈ Kset ε, ∀ v ∈ V₁, ∃ w ∈ V₁, (w : H₁) = σ₁ k v)
    (hσ₂ : IsURepOn (UJset ε) σ₂) (hD₂ : IsDerivedOn ε σ₂ D₂ E₂) (hV₂ : IsKIrrHW ε E₂ (lowK ε lam) V₂)
    (hc₂ : ∀ v ∈ V₂, casimir E₂ v = (casVal lam : ℂ) • v)
    (hVK₂ : ∀ k ∈ Kset ε, ∀ v ∈ V₂, ∃ w ∈ V₂, (w : H₂) = σ₂ k v)
    (U : closGen E₁ V₁ ≃ₗᵢ[ℂ] closGen E₂ V₂)
    (hU : ∀ g ∈ UJset ε, ∀ x y : closGen E₁ V₁,
      (x : H₁) = σ₁ g (y : H₁) → ((U x : closGen E₂ V₂) : H₂) = σ₂ g ((U y : closGen E₂ V₂) : H₂))
    (x : D₁) (hx : x ∈ genSub E₁ V₁) (x' : closGen E₁ V₁) (hx' : (x' : H₁) = x) :
    ∃ y : D₂, y ∈ genSub E₂ V₂ ∧ ((U x' : closGen E₂ V₂) : H₂) = y ∧
      ∀ (a b : Fin n) (x'' : closGen E₁ V₁), (x'' : H₁) = ((E₁ a b x : D₁) : H₁) →
        ((U x'' : closGen E₂ V₂) : H₂) = ((E₂ a b y : D₂) : H₂) := by
  classical
  have hst₁ := closGen_stable hgap hσ₁ hD₁ hV₁ hc₁ hVK₁
  have hint : ∀ g ∈ UJset ε, ∀ z ∈ closGen E₁ V₁, ICD.ext U (σ₁ g z) = σ₂ g (ICD.ext U z) :=
    fun g hg z hz => ICD.ext_intertw U hU hst₁ hg hz

  have hV12 : ∀ v ∈ V₁, ∃ w ∈ V₂, (w : H₂) = ICD.ext U (v : H₁) := by
    have hK := data_isKTypeOf hgap hσ₁ hD₁ hV₁ hc₁ hVK₁
    have hle : V₁.map D₁.subtype ≤ closGen E₁ V₁ := by
      rintro _ ⟨v, hv, rfl⟩
      exact ICD.mem_closGen (ICD.le_gen E₁ V₁ hv)
    have hT := ICD.ktype_map (σ₂ := σ₂) (closGen E₁ V₁) (ICD.ext U : H₁ →ₗ[ℂ] H₂)
      (fun z hz w hw h => ICD.ext_inj U hz hw h)
      (fun g hg z hz => hint g (smd_inUJ_of_Kset hg) z hz)
      (fun g hg z hz => hst₁ g (smd_inUJ_of_Kset hg) z hz) hle hK
    have hS2 : (V₁.map D₁.subtype).map (ICD.ext U : H₁ →ₗ[ℂ] H₂) ≤ closGen E₂ V₂ := by
      rintro _ ⟨z, -, rfl⟩
      exact ICD.ext_mem U z
    have heq := data_lowK_eq hgap hσ₂ hD₂ hV₂ hc₂ hVK₂ _ hS2 hT
    intro v hv
    have hm : (ICD.ext U : H₁ →ₗ[ℂ] H₂) (D₁.subtype v) ∈
        (V₁.map D₁.subtype).map (ICD.ext U : H₁ →ₗ[ℂ] H₂) :=
      Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hv)
    rw [heq] at hm
    obtain ⟨w, hw, e⟩ := hm
    exact ⟨w, hw, e⟩

  let P : Submodule ℂ D₁ :=
    { carrier := {z | z ∈ genSub E₁ V₁ ∧ ∃ y : D₂, y ∈ genSub E₂ V₂ ∧ ICD.ext U (z : H₁) = (y : H₂)}
      add_mem' := by
        rintro a b ⟨ha, ya, hya, ea⟩ ⟨hb, yb, hyb, eb⟩
        exact ⟨add_mem ha hb, ya + yb, add_mem hya hyb, by simp [ea, eb]⟩
      zero_mem' := ⟨zero_mem _, 0, zero_mem _, by simp⟩
      smul_mem' := by
        rintro c a ⟨ha, ya, hya, ea⟩
        exact ⟨Submodule.smul_mem _ c ha, c • ya, Submodule.smul_mem _ c hya, by simp [ea]⟩ }
  have hle : genSub E₁ V₁ ≤ P := by
    refine ICD.gen_le (fun v hv => ?_) (fun a b z hz => ?_)
    · obtain ⟨w, hw, e⟩ := hV12 v hv
      exact ⟨ICD.le_gen E₁ V₁ hv, w, ICD.le_gen E₂ V₂ hw, e.symm⟩
    · obtain ⟨hz1, y, hy, e⟩ := hz
      exact ⟨ICD.gen_stable hz1 a b, E₂ a b y, ICD.gen_stable hy a b,
        ICD.map_E hD₁ hD₂ (ICD.ext U) (closGen E₁ V₁) hint z (ICD.mem_closGen hz1) y e a b⟩
  obtain ⟨-, y, hy, e⟩ := hle hx
  refine ⟨y, hy, ?_, fun a b x'' hx'' => ?_⟩
  · rw [← ICD.ext_apply', hx', e]
  · rw [← ICD.ext_apply', hx'',
      ICD.map_E hD₁ hD₂ (ICD.ext U) (closGen E₁ V₁) hint x (ICD.mem_closGen hx) y e a b]
end ReciprocityTheory.ChartRestriction.DS
