-- Prove2me | Definitions.hex_4a.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PPtsAbsMeasurable
-- name    : GroundTheory_HeightsAndTheta_Heights_Intersections_PPtsAbsMeasurable
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T16:17:13.679643+00:00
-- url     : https://prove2.me/theorems/4a823f2b-7118-516e-b663-fa3b4e853e0a
-- title:
--   PPts Abs Measurable
-- statement:
--   Definitions and structural lemmas for PPts Abs Measurable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PPtsAbsMeasurable.lean

import Mathlib
import Definitions.hex_21.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StPtsAbsMeasurable
import Definitions.hex_b2.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridge
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Definitions.hex_d1.hex_8b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterHironaka
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.Inter
open MvPolynomial MeasureTheory Set Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M
namespace PointsAbsMeasurable
section PushForward
variable {e : ℕ} {X : Type} [TopologicalSpace X]
end PushForward
section Res
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {P J : Ideal (MRing ι)} {e : ℕ}
end Res
end PointsAbsMeasurable
end GroundTheory.Heights₂.Heights.Inter


