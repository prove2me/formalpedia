-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.chart_image_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:35:06.151793+00:00
-- url     : https://prove2.me/submissions/6f706619-cd61-41fb-926c-326ebab8049d

import Mathlib
import Definitions.hex_52.hex_50.Def_ReciprocityTheory_AnalyticForms_LeviForms_PullDominateStatement
import Definitions.hex_a8.hex_90.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CompChartEventuallyEq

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
variable {e e' : ℕ} {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution {A : FinHolAtlas e X} {A' : FinHolAtlas e' X'} {h : X' → X}
    (j : Fin A'.n) (k : Fin A.n) {t : Fin e' → ℂ}
    (hk : h ((A'.chart j).symm t) ∈ (A.chart k).source) :
    (A.chart k ∘ h ∘ (A'.chart j).symm) t ∈ (A.chart k).target ∧
      (A.chart k).symm ((A.chart k ∘ h ∘ (A'.chart j).symm) t) = h ((A'.chart j).symm t) := by
  exact ⟨(A.chart k).map_source hk, (A.chart k).left_inv hk⟩
end GlobalTheory.CompanionTheory.Ar.Giv
