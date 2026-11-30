-- Prove2me | Definitions.hex_b2.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_MetricLocal
-- name    : GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_MetricLocal
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T08:33:24.272732+00:00
-- url     : https://prove2.me/theorems/b24dd576-57cf-5590-a76c-9ee2c7fea3cb
-- title:
--   Metric Local
-- statement:
--   Definitions and structural lemmas for Metric Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/MetricLocal.lean

import Mathlib
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_ff.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterExtLocal
import Definitions.hex_3e.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PThmIUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.ForSecondHalf
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2
noncomputable section
namespace MetricLocal
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
end MetricLocal
end
end GroundTheory.Heights₂.Heights.ForSecondHalf


