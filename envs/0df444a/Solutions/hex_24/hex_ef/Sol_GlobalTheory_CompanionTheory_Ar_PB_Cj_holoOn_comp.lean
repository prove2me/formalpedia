-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.Cj.holoOn_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:18:09.272028+00:00
-- url     : https://prove2.me/submissions/23b45555-4e2f-4753-b48d-0282f40e1272

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_ff.hex_77.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SameOrbitRefl
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.Cj
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.PB.Cj
theorem _root_.solution {e : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : FinHolAtlas e X} {B : FinHolAtlas e Y} {g : X → Y} (hg : HoloMap A B g) {V : Set Y}
    {G : Y → ℂ} (hG : B.HoloOn V G) : A.HoloOn (g ⁻¹' V) (G ∘ g) := by
  intro j w hw
  obtain ⟨k, hk⟩ := B.cover (g ((A.chart j).symm w))
  have hw' : w ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' (g ⁻¹' (B.chart k).source) := ⟨hw.1, hk⟩
  have h1 := hg.2 j k w hw'
  have h2 : AnalyticAt ℂ (G ∘ (B.chart k).symm) ((B.chart k ∘ g ∘ (A.chart j).symm) w) := by
    refine hG k _ ⟨(B.chart k).map_source hk, ?_⟩
    simp only [Function.comp, Set.mem_preimage, (B.chart k).left_inv hk]
    exact hw.2
  have h3 := h2.comp h1
  refine h3.congr ?_
  have hc : ContinuousAt (g ∘ (A.chart j).symm) w :=
    hg.1.continuousAt.comp ((A.chart j).continuousAt_symm hw.1)
  filter_upwards [hc ((B.chart k).open_source.mem_nhds hk)] with w' hw''
  have hw3 : g ((A.chart j).symm w') ∈ (B.chart k).source := hw''
  simp only [Function.comp, (B.chart k).left_inv hw3]
end GlobalTheory.CompanionTheory.Ar.PB.Cj
