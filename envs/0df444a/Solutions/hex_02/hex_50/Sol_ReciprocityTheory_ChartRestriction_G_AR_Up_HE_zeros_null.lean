-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.HE.zeros_null
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:45:28.964287+00:00
-- url     : https://prove2.me/submissions/562821f3-fdaf-499f-b963-a695f41292ac

import Definitions.hex_9d.hex_bd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfF
import Definitions.hex_88.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfG
import Theorems.hex_96.hex_3e.Thm_ReciprocityTheory_L2DbarEstimates_C_extNull
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_d2.hex_a7.Thm_ReciprocityTheory_L2DbarEstimates_extNull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.HE
open ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Metric Filter Complex
open scoped ContDiff ComplexConjugate
noncomputable section
variable {n : ℕ} {U : Set (V n)}
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.HE
theorem _root_.solution (hU : IsOpen U) {g : V n → ℂ} (hg : DifferentiableOn ℂ g U)
    (hgn : ∀ W : Set (V n), IsOpen W → W ⊆ U → W.Nonempty → ∃ y ∈ W, g y ≠ 0) :
    volume {y | y ∈ U ∧ g y = 0} = 0 := by
  apply measure_null_of_locally_null
  intro x hx
  obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 hU x hx.1
  refine ⟨{y | y ∈ U ∧ g y = 0} ∩ ball x ρ, inter_mem_nhdsWithin _ (ball_mem_nhds x hρ), ?_⟩
  obtain ⟨y, hy, hgy⟩ := hgn (ball x ρ) isOpen_ball hsub ⟨x, mem_ball_self hρ⟩
  have := extNull n x ρ g (hg.mono hsub) ⟨y, hy, hgy⟩
  exact measure_mono_null (fun z (hz : z ∈ {y | y ∈ U ∧ g y = 0} ∩ ball x ρ) =>
    (⟨hz.2, hz.1.2⟩ : z ∈ ball x ρ ∩ {y | g y = 0})) this
end ReciprocityTheory.ChartRestriction.G.AR.Up.HE
