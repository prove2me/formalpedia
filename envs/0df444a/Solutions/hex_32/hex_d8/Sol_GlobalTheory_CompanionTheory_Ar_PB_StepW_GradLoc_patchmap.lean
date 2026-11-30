-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc.patchmap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:16:57.195641+00:00
-- url     : https://prove2.me/submissions/39a671fd-d837-463b-92ce-5806df2bfa3b

import Mathlib
import Definitions.hex_3a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HasStepCharts
import Definitions.hex_8e.hex_70.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SelM
import Definitions.hex_94.hex_71.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsClosedSectionBoundary
import Definitions.hex_f3.hex_95.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LinearIndependentMulSelM
import Definitions.hex_c1.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GramMatrixSubScalarPosSemidefStatement
import Definitions.hex_0f.hex_53.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagGapHolomorphicPullbackFourth
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc
namespace GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc
theorem _root_.solution : ∀ (e n : ℕ) (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (A : FinHolAtlas e X) (B B' : FinHolAtlas n Y) (pr : X → Y), HoloMap A B pr → B.Compatible B' → ∀ (i : Fin A.n) (k : Fin B'.n) (x₀ : X), x₀ ∈ (A.chart i).source → pr x₀ ∈ (B'.chart k).source → AnalyticAt ℂ (B'.chart k ∘ pr ∘ (A.chart i).symm) (A.chart i x₀) := by
  intro e n X Y _ _ A B B' pr hp hc i k x₀ hi hk
  obtain ⟨j', hj'⟩ := B.cover (pr x₀)
  have hu₀ := (A.chart i).map_source hi
  have hsx : (A.chart i).symm (A.chart i x₀) = x₀ := (A.chart i).left_inv hi
  have h1 : AnalyticAt ℂ (B.chart j' ∘ pr ∘ (A.chart i).symm) (A.chart i x₀) :=
    hp.2 i j' _ ⟨hu₀, by show pr ((A.chart i).symm (A.chart i x₀)) ∈ (B.chart j').source; rw [hsx]; exact hj'⟩
  have h2 : AnalyticAt ℂ (B'.chart k ∘ (B.chart j').symm) (B.chart j' (pr x₀)) :=
    hc.1 j' k _ ⟨(B.chart j').map_source hj', by
      show (B.chart j').symm (B.chart j' (pr x₀)) ∈ (B'.chart k).source; rw [(B.chart j').left_inv hj']; exact hk⟩
  have h3 := AnalyticAt.comp_of_eq h2 h1 (by simp only [Function.comp, hsx])
  refine h3.congr ?_
  have hprc : ContinuousAt (fun u => pr ((A.chart i).symm u)) (A.chart i x₀) :=
    hp.1.continuousAt.comp ((A.chart i).continuousAt_symm hu₀)
  have hev : ∀ᶠ u in nhds (A.chart i x₀), pr ((A.chart i).symm u) ∈ (B.chart j').source :=
    hprc.eventually_mem ((B.chart j').open_source.mem_nhds (by simpa only [hsx] using hj'))
  filter_upwards [hev] with u hu
  simp only [Function.comp]
  rw [(B.chart j').left_inv hu]
end GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc
