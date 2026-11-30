-- Prove2me | solution 1 for GlobalTheory.T.smoothOn_of_chart_levi_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:15:20.223263+00:00
-- url     : https://prove2.me/submissions/3af09c45-91a3-421a-8216-874f523e19cd

import Mathlib
import Definitions.hex_30.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SmoothOnOfChartLeviNonneg
import Mathlib
import Definitions.hex_d6.hex_3c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegGlue
import Definitions.hex_4a.hex_b9.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartC
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_f6.hex_83.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SmoothOnOfChartLeviNonnegStatement
import Theorems.hex_4b.hex_0c.Thm_GlobalTheory_CompanionTheory_Metric_PshBack_smoothOn_isPshOn_chartBack


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] (A B : FinHolAtlas e X) (th : LocPot X) (x₀ : X) (j : Fin B.n) (V : Set (Fin e → ℂ)) (g : (Fin e → ℂ) → ℝ), A.Compatible B → IsPotential A th → (B.chart j).source ⊆ th.U x₀ → IsOpen V → V ⊆ (B.chart j).target → ContDiffOn ℝ ∞ g V → (∀ z ∈ V, ∀ w : Fin e → ℂ, 0 ≤ levi (fun z' => th.φ x₀ ((B.chart j).symm z') + g z') z w) → A.SmoothOn ((B.chart j).source ∩ B.chart j ⁻¹' V) (g ∘ B.chart j) ∧ IsPshOn A ((B.chart j).source ∩ B.chart j ⁻¹' V) (th + LocPot.ofFun (g ∘ B.chart j)) := by
  first | exact @GlobalTheory.CompanionTheory.Metric.PshBack.smoothOn_isPshOn_chartBack | exact GlobalTheory.CompanionTheory.Metric.PshBack.smoothOn_isPshOn_chartBack | (intros; apply GlobalTheory.CompanionTheory.Metric.PshBack.smoothOn_isPshOn_chartBack <;> assumption)
end _root_.GlobalTheory.T
