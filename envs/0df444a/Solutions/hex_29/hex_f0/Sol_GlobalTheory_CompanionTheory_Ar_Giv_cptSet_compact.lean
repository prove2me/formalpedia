-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.cptSet_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:09:39.183713+00:00
-- url     : https://prove2.me/submissions/04c20407-02d9-4ee2-906c-5772285b0a0e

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
theorem _root_.solution [CompactSpace X] (A : FinHolAtlas e X) (P : ChartPartition A) {K : Set X}
    (hK : IsClosed K) (j : Fin A.n) : IsCompact (cptSet A P K j) := by
  exact (hK.isCompact.inter_right (isClosed_tsupport _)).image_of_continuousOn
    ((A.chart j).continuousOn.mono fun x hx => P.tsupport_subset j hx.2)
end GlobalTheory.CompanionTheory.Ar.Giv
