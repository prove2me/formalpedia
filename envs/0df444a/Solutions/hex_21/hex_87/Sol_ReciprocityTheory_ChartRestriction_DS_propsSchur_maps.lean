-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.propsSchur_maps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:32:11.04253+00:00
-- url     : https://prove2.me/submissions/95979b96-3aea-4db1-988e-11fe89cf2c5b

import Definitions.hex_4a.hex_79.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_ExistsKhwGenSubOfKType
import Definitions.hex_f0.hex_a6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsLowK
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_0e.hex_3f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsSchur
import Theorems.hex_3c.hex_bc.Thm_ReciprocityTheory_ChartRestriction_DS_propsSchur_kset_mem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_42.hex_33.Thm_ReciprocityTheory_ChartRestriction_DS_data_closGen_eq_top
import Theorems.hex_1b.hex_3a.Thm_ReciprocityTheory_ChartRestriction_DS_data_isKTypeOf
import Theorems.hex_bc.hex_57.Thm_ReciprocityTheory_ChartRestriction_DS_data_lowK_eq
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
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {ε : Fin n → Bool}
  {lam : Fin n → ℝ} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H}
  {E : Fin n → Fin n → Module.End ℂ D} {V : Submodule ℂ D}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (hgap : StdGap ε lam) (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E)
    (hV : IsKIrrHW ε E (lowK ε lam) V) (hc : ∀ v ∈ V, casimir E v = (casVal lam : ℂ) • v)
    (hVK : ∀ k ∈ Kset ε, ∀ v ∈ V, ∃ w ∈ V, (w : H) = σ k v) (hirr : Formalism.MainNotions.S.IsIrredOn (UJset ε) σ) (hV0 : V ≠ ⊥) (A : H →L[ℂ] H)
    (hA : ∀ g ∈ UJset ε, ∀ x, A (σ g x) = σ g (A x)) : ∀ x ∈ V.map D.subtype, A x ∈ V.map D.subtype := by
  have hS := data_isKTypeOf hgap hσ hD hV hc hVK
  have htop := data_closGen_eq_top hgap hσ hD hV hc hVK hirr hV0
  have hlow := data_lowK_eq hgap hσ hD hV hc hVK
  set S := V.map D.subtype with hSdef
  obtain ⟨hfd, hKs, hirrK, ⟨v0, hv0S, hv0, hv0w⟩, hcd⟩ := hS
  have hKU : ∀ g ∈ Formalism.REAL.Kset ε, g ∈ UJset ε := fun g hg => propsSchur_kset_mem hg
  let N : Submodule ℂ H := S ⊓ LinearMap.ker (A : H →ₗ[ℂ] H)
  have hNK : Formalism.MainNotions.S.IsKStableOn ε σ N := by
    intro g hg v hv
    refine ⟨hKs g hg v hv.1, ?_⟩
    have h2 : A v = 0 := by simpa using hv.2
    show (A : H →ₗ[ℂ] H) (σ g v) = 0
    simp [hA g (hKU g hg), h2]
  rcases hirrK N inf_le_left hNK with hN | hN
  · have hinj : ∀ x ∈ S, A x = 0 → x = 0 := fun x hx h0 => by
      have hxN : x ∈ N := ⟨hx, by simpa using h0⟩
      rw [hN] at hxN
      simpa using hxN
    let T : Submodule ℂ H := S.map (A : H →ₗ[ℂ] H)
    have hT : Formalism.MainNotions.S.IsKTypeOf ε σ (lowK ε lam) T := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · haveI := hfd
        infer_instance
      · intro g hg w hw
        obtain ⟨x, hx, rfl⟩ := hw
        exact ⟨σ g x, hKs g hg x hx, by simp [hA g (hKU g hg)]⟩
      · intro S' hS'T hS'K
        let P : Submodule ℂ H := S ⊓ S'.comap (A : H →ₗ[ℂ] H)
        have hPK : Formalism.MainNotions.S.IsKStableOn ε σ P := by
          intro g hg v hv
          refine ⟨hKs g hg v hv.1, ?_⟩
          have h2 : A v ∈ S' := hv.2
          show A (σ g v) ∈ S'
          rw [hA g (hKU g hg)]
          exact hS'K g hg _ h2
        rcases hirrK P inf_le_left hPK with hP | hP
        · left
          rw [eq_bot_iff]
          intro w hw
          obtain ⟨x, hx, rfl⟩ := hS'T hw
          have hxP : x ∈ P := ⟨hx, hw⟩
          rw [hP] at hxP
          have : x = 0 := by simpa using hxP
          simp [this]
        · right
          refine le_antisymm hS'T ?_
          rintro w ⟨x, hx, rfl⟩
          have hxP : x ∈ P := hP ▸ hx
          exact hxP.2
      · refine ⟨A v0, ⟨v0, hv0S, rfl⟩, fun h => hv0 (hinj v0 hv0S h), ?_⟩
        intro θ hθ
        rw [← hA _ (hKU _ hθ), hv0w θ hθ, map_smul]
      · intro μ w hw hw0 hww
        obtain ⟨x, hx, rfl⟩ := hw
        refine hcd μ x hx (fun h => hw0 (by simp [h])) ?_
        intro θ hθ
        have h1 := hww θ hθ
        have h3 : A (σ (Matrix.diagonal (fun a => Complex.exp ((θ a : ℂ) * Complex.I))) x -
            Complex.exp (((∑ a, μ a * θ a : ℝ) : ℂ) * Complex.I) • x) = 0 := by
          rw [map_sub, map_smul, hA _ (hKU _ hθ)]
          exact sub_eq_zero.mpr h1
        have hmem : σ (Matrix.diagonal (fun a => Complex.exp ((θ a : ℂ) * Complex.I))) x -
            Complex.exp (((∑ a, μ a * θ a : ℝ) : ℂ) * Complex.I) • x ∈ S :=
          S.sub_mem (hKs _ hθ x hx) (S.smul_mem _ hx)
        exact sub_eq_zero.mp (hinj _ hmem h3)
    have hTle : T ≤ closGen E V := by rw [htop]; exact le_top
    have hTS := hlow T hTle hT
    intro x hx
    rw [← hTS]
    exact ⟨x, hx, rfl⟩
  · intro x hx
    have hxN : x ∈ N := hN ▸ hx
    have h0 : A x = 0 := by simpa using hxN.2
    rw [h0]
    exact S.zero_mem
end ReciprocityTheory.ChartRestriction.DS
