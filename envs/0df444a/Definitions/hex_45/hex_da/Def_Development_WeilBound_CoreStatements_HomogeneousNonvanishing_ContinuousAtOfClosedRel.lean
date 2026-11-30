-- Prove2me | Definitions.hex_45.hex_da.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ContinuousAtOfClosedRel
-- name    : Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ContinuousAtOfClosedRel
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T09:00:38.971805+00:00
-- url     : https://prove2.me/theorems/45daba4e-b971-4dc5-921a-6e24a430b1fb
-- title:
--   Continuous At Of Closed Rel
-- statement:
--   Definitions and structural lemmas for Continuous At Of Closed Rel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/ContinuousAtOfClosedRel.lean

import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M Filter Topology Set
section Charts
variable {e : ℕ} {X : Type} [TopologicalSpace X]
end Charts
section Orbit
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
def Minors (z z' : (Σ k, ι k) → ℂ) : Prop := ∀ k i j, z ⟨k, i⟩ * z' ⟨k, j⟩ = z ⟨k, j⟩ * z' ⟨k, i⟩
end Orbit
end PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts


