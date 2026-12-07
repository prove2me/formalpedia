-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.indMap_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:34:07.902489+00:00
-- url     : https://prove2.me/submissions/0c89ff60-1e82-436e-ab3a-f8f8d4a66450

import Definitions.hex_25.hex_e7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PIndMapF
import Definitions.hex_b0.hex_b8.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PIndMap
import Theorems.hex_3d.hex_ab.Thm_PositivityTheory_Rg_Rs_InducedTensorMap_Main_act_fin_val
import Theorems.hex_26.hex_52.Thm_PositivityTheory_Rg_Rs_InducedTensorMap_Main_act_cpt_val
import Theorems.hex_8a.hex_07.Thm_PositivityTheory_Rg_Rs_InducedTensorMap_Main_finVec_of_equiv
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_47.hex_a9.Thm_GlobalTheory_RowPar_LocWIndep_at
import Theorems.hex_d1.hex_4e.Thm_GlobalTheory_WeilDeligne_WD_ind
import Theorems.hex_7a.hex_6b.Thm_PositivityTheory_Rg_Rs_InducedTensorMap_ind_left
import Theorems.hex_d1.hex_14.Thm_PositivityTheory_Rg_Rs_InducedTensorMap_ind_levi
import Theorems.hex_b2.hex_9c.Thm_PositivityTheory_Rg_Rs_InducedTensorMap_ind_lie
import Theorems.hex_f6.hex_19.Thm_PositivityTheory_Rg_Rs_InducedTensorMap_ind_mem_Sm
import Theorems.hex_e3.hex_94.Thm_PositivityTheory_Rg_Rs_InducedTensorMap_ind_rt
import Theorems.hex_aa.hex_a2.Thm_PositivityTheory_Rg_Rs_InducedTensorMap_res_apply
import Theorems.hex_ce.hex_08.Thm_PositivityTheory_Rg_Rs_InducedTensorMap_tensOp_sum
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin
open scoped ContDiff
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs
open InducedTensorMap InducedTensorMap.Main
namespace PositivityTheory.Rg.Rs
theorem _root_.solution : IndMap := by
  intro E _ _ _ r s V U₁ U₂ T f₁ f₂ hV hVa hU₁ hU₂ hT hTi hf₁ hf₂
  have H : Good U₁ U₂ f₁ f₂ := ⟨hU₁, hU₂, hf₁, hf₂⟩
  have hI : ∀ φ ∈ V, T φ ∈ indSub U₁ U₂ := fun φ hφ => ⟨(hTi φ hφ).1, fun k g => (hTi φ hφ).2 k g⟩
  have hK : ∀ φ ∈ V, T φ ∈ finVec (cptRep E (r + s)) := fun φ hφ => finVec_of_equiv hT hφ (hVa φ hφ).kfin
  let L : V →ₗ[ℂ] Sm E (r + s) :=
    { toFun := fun φ => ⟨ind f₁ f₂ (T φ.1).1, ind_mem_Sm H (hI _ φ.2) (hK _ φ.2)⟩
      map_add' := fun φ ψ => Subtype.ext (by
        change ind f₁ f₂ (T (φ.1 + ψ.1)).1 = ind f₁ f₂ (T φ.1).1 + ind f₁ f₂ (T ψ.1).1
        rw [map_add, Submodule.coe_add, map_add])
      map_smul' := fun c φ => Subtype.ext (by
        change ind f₁ f₂ (T (c • φ.1)).1 = c • ind f₁ f₂ (T φ.1).1
        rw [map_smul, Submodule.coe_smul, map_smul]) }
  obtain ⟨T', hT'⟩ := LinearMap.exists_extend L
  have e : ∀ φ (hφ : φ ∈ V), (T' φ).1 = ind f₁ f₂ (T φ).1 := fun φ hφ =>
    congrArg Subtype.val (LinearMap.congr_fun hT' ⟨φ, hφ⟩)
  refine ⟨T', fun o φ hφ => ?_, fun φ hφ x g => ?_, fun φ hφ k g n ψ₁ ψ₂ _ _ hs m => ?_⟩
  · have ho := hV o φ hφ
    apply Subtype.ext
    rw [e _ ho, hT o φ hφ]
    cases o with
    | fin g =>
      rw [act_fin_val, act_fin_val, e _ hφ]
      funext x
      exact ind_rt H (hI φ hφ) 1 g x
    | cpt k =>
      rw [act_cpt_val, act_cpt_val, e _ hφ]
      funext x
      exact ind_rt H (hI φ hφ) k 1 x
    | lie X =>
      have hX : lie E (r + s) X (T φ) ∈ indSub U₁ U₂ := by
        have := hT (.lie X) φ hφ
        change T (lie E (r + s) X φ) = lie E (r + s) X (T φ) at this
        rw [← this]
        exact hI _ (hV (.lie X) φ hφ)
      change ind f₁ f₂ (lie E (r + s) X (T φ)).1 = lieD X (T' φ).1
      rw [e _ hφ]
      exact ind_lie H (hI φ hφ) (hK φ hφ) X hX
  · rw [e φ hφ]
    exact ind_left H (hI φ hφ) x g
  · rw [e φ hφ]
    have hres : res (cf (r + s) k g) (T φ).1 = fun m => ∑ i, (ψ₁ i).1 m.1 * (ψ₂ i).1 m.2 := funext hs
    have h1 := congrFun (ind_levi H (hI φ hφ) k g) m
    rw [res_apply] at h1
    change ind f₁ f₂ (T φ).1 (lev (Ad E) r s m * cf (r + s) k g) = _
    rw [h1, hres, tensOp_sum]
end PositivityTheory.Rg.Rs
