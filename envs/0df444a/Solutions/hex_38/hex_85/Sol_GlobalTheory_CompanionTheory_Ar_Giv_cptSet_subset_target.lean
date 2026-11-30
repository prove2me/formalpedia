-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.cptSet_subset_target
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:06:48.546851+00:00
-- url     : https://prove2.me/submissions/9f83aff2-857b-4ae8-a7bf-2b8f6853bcee

import Mathlib
import Definitions.hex_fb.hex_a6.Def_ReciprocityTheory_AnalyticForms_LeviForms_ConvExpandStatement
import Definitions.hex_43.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CompactPartIntegralsTendsto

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
noncomputable section
open scoped ENNReal
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution (A : FinHolAtlas e X) (P : ChartPartition A) (K : Set X) (j : Fin A.n) :
    cptSet A P K j ⊆ (A.chart j).target := by
  rintro y ⟨x, ⟨-, hxs⟩, rfl⟩
  exact (A.chart j).map_source (P.tsupport_subset j hxs)
end GlobalTheory.CompanionTheory.Ar.Giv
