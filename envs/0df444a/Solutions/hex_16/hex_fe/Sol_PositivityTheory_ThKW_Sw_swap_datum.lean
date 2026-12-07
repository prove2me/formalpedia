-- Prove2me | solution 1 for PositivityTheory.ThKW.Sw.swap_datum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:46:32.670601+00:00
-- url     : https://prove2.me/submissions/e8c3b340-fcab-4278-877b-62762654db6c

import Mathlib
import Definitions.hex_86.hex_e8.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_Imports
import Definitions.hex_6e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDistributionAutomorphySourceGroup
import Definitions.hex_37.hex_8a.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LatH
import Definitions.hex_96.hex_f8.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_ContinuousDualG
import Theorems.hex_16.hex_bd.Thm_PositivityTheory_ThKW_Sw_continuous_trW
import Theorems.hex_a5.hex_0f.Thm_PositivityTheory_ThKW_Sw_continuous_dualG
import Theorems.hex_b1.hex_7e.Thm_PositivityTheory_ThKW_Sw_dualG_mem_GQ
import Theorems.hex_8f.hex_a0.Thm_PositivityTheory_ThKW_Sw_trW_heis
import Theorems.hex_81.hex_94.Thm_P2M_PositivityTheory_ThKW_Sw_trW_heis__070ea53ce3c6
import Theorems.hex_8b.hex_08.Thm_PositivityTheory_ThKW_Sw_theta_trW
import Theorems.hex_3e.hex_cc.Thm_P2M_PositivityTheory_ThKW_Sw_theta_trW__1c9a721a6202
import Theorems.hex_0a.hex_b0.Thm_PositivityTheory_ThKW_Sw_actO_tr
import Theorems.hex_1b.hex_eb.Thm_PositivityTheory_ThKW_Sw_swapOm_apply
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_54.hex_05.Thm_GlobalTheory_DualSwap_actO_tr
import Theorems.hex_30.hex_34.Thm_GlobalTheory_DualSwap_continuous_dualG
import Theorems.hex_98.hex_f3.Thm_GlobalTheory_DualSwap_det_inv_at
import Theorems.hex_ee.hex_93.Thm_GlobalTheory_DualSwap_supp_inv
import Theorems.hex_e1.hex_0d.Thm_GlobalTheory_DualSwap_swapOm_apply
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_72.hex_02.Thm_GlobalTheory_SplitHecke_IntM_transpose
import Theorems.hex_3f.hex_a8.Thm_GlobalTheory_UpqTopology_left_inv
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.Sw
open Formalism.IndefR.DatumF GlobalTheory.DualSwap
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (σ : E →ₐ[F] E)
variable {nS nT : ℕ} {JS JS' : Matrix (Fin nS) (Fin nS) E} {JT JT' : Matrix (Fin nT) (Fin nT) E}
  (hS : JS'ᵀ * JS = 1) (hT : JT'ᵀ * JT = 1) (ξ₀ : E) (ψ : AddChar (AF F) ℂ)
include hS hT
namespace PositivityTheory.ThKW.Sw
theorem _root_.solution {Tau : Type} [Fintype Tau] {tauE : Tau → (E →+* ℂ)} {χS χT : (AEF F E)ˣ →* Circle}
    {om : GAF σ JS × GAF σ JT →* Module.End ℂ (WOF F E nS nT → ℂ)}
    (h : IsWeilDatumOF σ JS JT tauE ξ₀ ψ χS χT om) :
    IsWeilDatumOF σ JT' JS' tauE ξ₀ ψ χT χS (swapOm σ hS hT om) := by
  refine ⟨h.std, h.hecT, h.hecS, h.resT, h.resS,
    fun p f hf => theta_trW' σ hS hT ξ₀ ψ (h.om_pres _ _ (theta_trW σ hS hT ξ₀ ψ hf)),
    fun g k w f hf => ?_, fun g hg k hk f hf => ?_,
    fun f hf w => (h.om_cont _ (theta_trW σ hS hT ξ₀ ψ hf) wᵀ).comp
      (((continuous_dualG σ hS).comp continuous_snd).prodMk ((continuous_dualG σ hT).comp continuous_fst)),
    fun μ 𝓕 hμ h𝓕 p f hf => ?_, fun e he g k hg hk x y hx hy => ?_⟩
  · rw [swapOm_apply, swapOm_apply, trW_heis σ hS hT, h.om_heis _ _ _ _
      (theta_trW σ hS hT ξ₀ ψ hf), trW_heis' σ hS hT, actO_tr, Matrix.transpose_transpose]
  · exact h.om_aut _ (dualG_mem_GQ σ hS hk) _ (dualG_mem_GQ σ hT hg) _ (theta_trW σ hS hT ξ₀ ψ hf)
  · have : IsTopologicalRing (AEF F E) := IsModuleTopology.isTopologicalRing (AF F) (AEF F E)
    have : IsTopologicalAddGroup (AEF F E) := IsTopologicalRing.to_topologicalAddGroup
    have : IsTopologicalAddGroup (WOF F E nS nT) := Pi.topologicalAddGroup
    have : IsTopologicalAddGroup (WOF F E nT nS) := Pi.topologicalAddGroup
    have : BorelSpace (WOF F E nS nT) := ⟨rfl⟩
    have : BorelSpace (WOF F E nT nS) := ⟨rfl⟩
    let e : WOF F E nT nS ≃ₜ+ WOF F E nS nT :=
      { toFun := fun x => xᵀ, invFun := fun x => xᵀ, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_add' := fun _ _ => rfl, continuous_toFun := continuous_trW, continuous_invFun := continuous_trW }
    let m : WOF F E nT nS ≃ᵐ WOF F E nS nT := e.toHomeomorph.toMeasurableEquiv
    have hH : (μ.map m).IsAddHaarMeasure := e.isAddHaarMeasure_map μ
    have hp : MeasurePreserving m.symm (μ.map m) μ := (m.measurable.measurePreserving μ).symm m
    have hF : IsAddFundamentalDomain (ratLF F E nS nT) (m.symm ⁻¹' 𝓕) (μ.map m) := by
      refine h𝓕.preimage_of_equiv hp.quasiMeasurePreserving
        (e := fun γ => (⟨γ.1ᵀ, by obtain ⟨γ, δ, rfl⟩ := γ; exact ⟨δᵀ, rfl⟩⟩ : ratLF F E nS nT)) ?_ fun γ x => rfl
      constructor
      · intro a b hab
        exact Subtype.ext (congrArg Matrix.transpose (congrArg Subtype.val hab))
      · rintro ⟨_, δ, rfl⟩
        exact ⟨⟨_, δᵀ, rfl⟩, rfl⟩
    have key := h.om_unit (μ.map m) _ hH hF (dualG σ hS p.2, dualG σ hT p.1) _ (theta_trW σ hS hT ξ₀ ψ hf)
    have e1 := hp.setLIntegral_comp_preimage_emb m.symm.measurableEmbedding
      (fun w => ‖swapOm σ hS hT om p f w‖ₑ ^ 2) 𝓕
    have e2 := hp.setLIntegral_comp_preimage_emb m.symm.measurableEmbedding (fun w => ‖f w‖ₑ ^ 2) 𝓕
    exact e1.symm.trans (key.trans e2)
  · obtain ⟨r, hr, H⟩ := h.om_split e he (dualG σ hS k) (dualG σ hT g)
      (supp_inv _ (matHomF σ JS' k) hk) (supp_inv _ (matHomF σ JT' g) hg) y⁻¹ x⁻¹
      (det_inv_at he.1 (matHomF σ JS' k) y hy) (det_inv_at he.1 (matHomF σ JT' g) x hx)
    refine ⟨r, hr, fun ℓ hℓ f hf => ?_⟩
    have := H (ℓ ∘ₗ (trW : (WOF F E nS nT → ℂ) ≃ₗ[ℂ] _).toLinearMap) (fun u hu f hf => by
      change ℓ (trW (heisOF σ JS JT ξ₀ ψ u f)) = ℓ (trW f)
      rw [trW_heis' σ hS hT]
      exact hℓ _ (fun i j => hu j i) _ (theta_trW' σ hS hT ξ₀ ψ hf)) _ (theta_trW σ hS hT ξ₀ ψ hf)
    have e1 : splitFacOF χS χT y⁻¹ x⁻¹ = splitFacOF χT χS x y := by
      rw [splitFacOF, splitFacOF, map_inv, map_inv, inv_inv, mul_comm]
    rw [e1] at this
    exact this
end PositivityTheory.ThKW.Sw
