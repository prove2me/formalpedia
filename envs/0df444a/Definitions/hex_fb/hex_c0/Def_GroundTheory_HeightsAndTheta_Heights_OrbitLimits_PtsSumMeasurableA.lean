-- Prove2me | Definitions.hex_fb.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PtsSumMeasurableA
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PtsSumMeasurableA
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T00:09:35.455387+00:00
-- url     : https://prove2.me/theorems/fbc02ff4-0141-4146-846e-9cc09a566de9
-- title:
--   Pts Sum Measurable A
-- statement:
--   Definitions and structural lemmas for Pts Sum Measurable A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PtsSumMeasurableA.lean

import Mathlib
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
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
namespace GroundTheory.Heights₂.Heights
open MeasureTheory Metric Filter Topology ReciprocityTheory.ChartRestriction.G.Geo
namespace PtsSumMeasurable
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {e : ℕ}
end PtsSumMeasurable
end GroundTheory.Heights₂.Heights


