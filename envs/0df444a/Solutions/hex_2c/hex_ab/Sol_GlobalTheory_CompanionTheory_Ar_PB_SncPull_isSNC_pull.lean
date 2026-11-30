-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.SncPull.isSNC_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:33:10.03258+00:00
-- url     : https://prove2.me/submissions/deea1a57-7334-4fdb-8785-b4ac280e236c

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_19.hex_fa.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Partition
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_71.hex_09.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CompatibleChartProductProjectionStatement
import Definitions.hex_73.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsSncAdaptedChartAtPointStatement
import Definitions.hex_f7.hex_88.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncAdaptedChartSectionFormStatement
import Definitions.hex_6e.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncAdaptedAtlasProjection
import Theorems.hex_77.hex_d5.Thm_GlobalTheory_CompanionTheory_Ar_PB_SncPull_holoOn_comp_pr
import Theorems.hex_5f.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_pullback
import Theorems.hex_9f.hex_28.Thm_GlobalTheory_T_compatible_chart_product_projection


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.SncPull
namespace GlobalTheory.CompanionTheory.Ar.PB.SncPull
theorem _root_.solution {e n : ℕ} {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    {A : FinHolAtlas e X} {Ab : FinHolAtlas n Z} {pr : X → Z} (hp : HoloMap A Ab pr)
    {L : LocPot Z} {s : Z → Z → ℂ} {nb : ℕ} {m : Fin nb → ℕ} {W : Fin nb → Set Z}
    (hsnc : IsSNC Ab L s m W)
    (hprod : ∀ x, ∃ (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) (kb : Fin Ab.n) (σ : Fin n ↪ Fin e),
      IsCompatChart A ψ ∧ x ∈ ψ.source ∧ (∀ x' ∈ ψ.source, pr x' ∈ (Ab.chart kb).source ∧
        ∀ i, Ab.chart kb (pr x') i = ψ x' (σ i))) :
    IsSNC A (L.pullback pr hp.1) (fun x y => s (pr x) (pr y)) m (fun k => pr ⁻¹' W k) := by
  intro x
  obtain ⟨ψb, hcb, hxb, hsub, σb, hinj, hW, u, hu, hu0, hfac⟩ := hsnc (pr x)
  obtain ⟨ψ, kb, σ, hc, hx, hpr⟩ := hprod x
  obtain ⟨ψ', hc', hsrc, hco⟩ := GlobalTheory.T.compatible_chart_product_projection e n X Z A Ab pr ψ kb σ ψb hc hcb hpr
  have hsrc' : ∀ y ∈ ψ'.source, pr y ∈ ψb.source := fun y hy => by
    rw [hsrc] at hy; exact hy.2
  refine ⟨ψ', hc', by rw [hsrc]; exact ⟨hx, hxb⟩, fun y hy => hsub (hsrc' y hy),
    fun k => (σb k).map σ, ?_, ?_, fun y => u (pr y), ?_, fun y hy => hu0 _ (hsrc' y hy), ?_⟩
  · intro k k' i hk hk'
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hk
    obtain ⟨b, hb, hab⟩ := Option.map_eq_some_iff.1 hk'
    obtain rfl := σ.injective hab
    exact hinj k k' _ ha hb
  · intro k
    ext y
    constructor
    · rintro ⟨hyW, hy⟩
      have h1 : pr y ∈ W k ∩ ψb.source := ⟨hyW, hsrc' y hy⟩
      rw [hW k] at h1
      obtain ⟨-, i, hi, h0⟩ := h1
      exact ⟨hy, σ i, by simp [hi], by rw [hco y hy]; exact h0⟩
    · rintro ⟨hy, i, hi, h0⟩
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hi
      rw [hco y hy] at h0
      have h1 : pr y ∈ W k ∩ ψb.source := by
        rw [hW k]; exact ⟨hsrc' y hy, a, ha, h0⟩
      exact ⟨h1.1, hy⟩
  · exact fun j => (holoOn_comp_pr hp hu j).mono fun t ht => ⟨ht.1, hsrc' _ ht.2⟩
  · intro y hy
    show s (pr x) (pr y) = _
    rw [hfac _ (hsrc' y hy)]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    cases h : σb k with
    | none => simp [h]
    | some i => simp [h, hco y hy]
end GlobalTheory.CompanionTheory.Ar.PB.SncPull
