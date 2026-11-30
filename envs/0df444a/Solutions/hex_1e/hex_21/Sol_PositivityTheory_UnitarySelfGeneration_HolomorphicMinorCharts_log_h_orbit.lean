-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts.log_h_orbit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:36:04.501925+00:00
-- url     : https://prove2.me/submissions/cd9fa27a-6583-4078-8908-96a174e2f97f

import Definitions.hex_45.hex_da.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ContinuousAtOfClosedRel
import Definitions.hex_a2.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedC
import Definitions.hex_69.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_IsFieldIntersection
import Definitions.hex_51.hex_b2.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_IsOpenHoloPreimage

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
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts
theorem _root_.solution (L : HermLine ι) {c : K → ℂ} (hc : ∀ k, c k ≠ 0) {z : (Σ k, ι k) → ℂ}
    (hz : ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) :
    Real.log (L.h fun p => c p.1 * z p) = Real.log ‖∏ k, c k ^ L.a k‖ + Real.log (L.h z) := by
  rw [L.smul c z hc, Real.log_mul (Finset.prod_ne_zero_iff.mpr fun k _ => zpow_ne_zero _ (norm_ne_zero_iff.mpr (hc k)))
    (L.pos z hz).ne']
  simp only [norm_prod, norm_zpow]
end PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts
