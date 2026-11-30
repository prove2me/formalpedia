-- Prove2me | Definitions.hex_56.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PtsSumMeasurableWeightA
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PtsSumMeasurableWeightA
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T12:25:39.271723+00:00
-- url     : https://prove2.me/theorems/5680d8fd-a584-44eb-bcf4-78fb3605f8e6
-- title:
--   Pts Sum Measurable Weight A
-- statement:
--   Definitions and structural lemmas for Pts Sum Measurable Weight A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PtsSumMeasurableWeightA.lean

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
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {e : ℕ}
end GroundTheory.Heights₂.Heights


