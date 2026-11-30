-- Prove2me | solution 1 for RootFieldNumerics.descend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:52:37.575026+00:00
-- url     : https://prove2.me/submissions/c141cbf5-2c7d-4c89-a76d-496de8d4507a

import Definitions.hex_f9.hex_6d.Def_Development_WeilBound_CoreStatements_FlagImmersions_Transport
import Definitions.hex_42.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RiemannExtensionOfLogGrowth
import Definitions.hex_74.hex_66.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeSheets
import Definitions.hex_86.hex_5c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AnalyticSubsetChartLocal
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_df.hex_19.Def_Development_WeilBound_CoreStatements_FlagImmersions_ContAtOfHoloOn
import Theorems.hex_ac.hex_5e.Thm_RootFieldNumerics_Desc_contAt_of_holoOn
import Theorems.hex_f7.hex_39.Thm_RootFieldNumerics_Desc_analytic_off
import Theorems.hex_8e.hex_d6.Thm_RootFieldNumerics_Desc_ext_manifold
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics
open Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Desc
namespace RootFieldNumerics
theorem _root_.solution : Descend := by
  intro e X Y _ _ _ _ _ _ A B h S U f hh hd hU hf
  classical
  rcases isEmpty_or_nonempty Y with hY | hY
  · refine ⟨0, fun k => ?_, fun y => isEmptyElim y⟩
    exact analyticOnNhd_const
  have hex : ∀ x, ∃ y, x ∉ S → h ⁻¹' {x} = {y} := fun x => by
    by_cases hx : x ∈ S
    · exact ⟨hY.some, fun h' => (h' hx).elim⟩
    · obtain ⟨y, hy⟩ := Set.ncard_eq_one.1 (hd.2.2.2.2.1 x hx)
      exact ⟨y, fun _ => hy⟩
  choose σ hσ₀ using hex
  have hσ : ∀ x ∉ S, h (σ x) = x := fun x hx => by
    have : σ x ∈ h ⁻¹' {x} := by rw [hσ₀ x hx]; rfl
    exact this
  have hσ' : ∀ y, h y ∉ S → σ (h y) = y := fun y hy => by
    have : y ∈ h ⁻¹' {h y} := rfl
    rw [hσ₀ _ hy] at this
    exact this.symm
  have hfc : ContinuousOn f (h ⁻¹' U) := fun y hy => (contAt_of_holoOn B hf hy).continuousWithinAt
  obtain ⟨F, hF, he⟩ := ext_manifold (u := fun x => f (σ x)) hd.1 hd.2.1 hU
    (fun k q hq h1 h2 => analytic_off hh hd hf σ hσ hσ' k hq h1 h2) (fun x hx => by
      obtain ⟨K, hK, hKU, hKc⟩ := local_compact_nhds (hU.mem_nhds hx)
      have hc : IsCompact (h ⁻¹' K) := (hKc.isClosed.preimage hh.1).isCompact
      obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn (hfc.mono (Set.preimage_mono hKU))
      refine ⟨C, ?_⟩
      filter_upwards [hK] with x' h1 h2
      exact hC _ (by show h (σ x') ∈ K; rwa [hσ x' h2]))
  refine ⟨F, hF, fun y hy => ?_⟩
  have hden : Dense (h ⁻¹' S)ᶜ := interior_eq_empty_iff_dense_compl.1 hd.2.2.2.1
  have ho : IsOpen (h ⁻¹' U) := hU.preimage hh.1
  refine Set.EqOn.of_subset_closure (f := fun y => F (h y)) (g := f) (s := h ⁻¹' U ∩ (h ⁻¹' S)ᶜ) (t := h ⁻¹' U)
    (fun y' hy' => ?_) (fun y' hy' => ?_) hfc Set.inter_subset_left (hden.open_subset_closure_inter ho) hy
  · show F (h y') = f y'
    rw [he _ hy'.1 hy'.2, hσ' _ hy'.2]
  · exact ((contAt_of_holoOn A hF hy').comp hh.1.continuousAt).continuousWithinAt
end RootFieldNumerics
