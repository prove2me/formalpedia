-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts.holo_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T23:47:38.155447+00:00
-- url     : https://prove2.me/submissions/0b52a75d-4ff8-4c31-a74b-122006e3291d

import Definitions.hex_45.hex_da.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ContinuousAtOfClosedRel
import Definitions.hex_a2.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedC
import Definitions.hex_69.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_IsFieldIntersection
import Definitions.hex_51.hex_b2.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_IsOpenHoloPreimage
import Theorems.hex_c7.hex_32.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_holo_analyticAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M Filter Topology Set
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap)
set_option linter.unusedSectionVars false
variable {e e' : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
namespace PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts
theorem _root_.solution {A : FinHolAtlas e X} {B : FinHolAtlas e' Y} {ρ : Y → X} {N : Set Y} {V : Set X} {g : X → ℂ}
    (hg : A.HoloOn V g) (hN : ∀ y ∈ N, ρ y ∈ V) (hc : ∀ y ∈ N, ContinuousAt ρ y)
    (ha : ∀ y ∈ N, ∀ j k, y ∈ (B.chart j).source → ρ y ∈ (A.chart k).source →
      AnalyticAt ℂ (A.chart k ∘ ρ ∘ (B.chart j).symm) (B.chart j y)) : B.HoloOn N fun y => g (ρ y) := by
  intro j w hw
  obtain ⟨k, hk⟩ := A.cover (ρ ((B.chart j).symm w))
  have h1 := ha _ hw.2 j k ((B.chart j).map_target hw.1) hk
  rw [(B.chart j).right_inv hw.1] at h1
  refine (AnalyticAt.comp (f := A.chart k ∘ ρ ∘ (B.chart j).symm) (holo_analyticAt hg k hk (hN _ hw.2)) h1).congr ?_
  filter_upwards [((hc _ hw.2).comp ((B.chart j).continuousAt_symm hw.1)) ((A.chart k).open_source.mem_nhds hk)]
    with v hv
  simp only [Function.comp_apply]
  exact congrArg g ((A.chart k).left_inv hv)
end PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts
