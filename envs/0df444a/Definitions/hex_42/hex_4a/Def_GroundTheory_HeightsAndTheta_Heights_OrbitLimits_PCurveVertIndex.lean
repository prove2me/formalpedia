-- Prove2me | Definitions.hex_42.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCurveVertIndex
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCurveVertIndex
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:41:01.461089+00:00
-- url     : https://prove2.me/theorems/424aa333-309f-5f38-9ffd-1089b173d3a3
-- title:
--   PCurve Vert Index
-- statement:
--   Definitions and structural lemmas for PCurve Vert Index, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveVertIndex.lean

import Mathlib
import Definitions.hex_6e.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveVertIndexSteps
import Definitions.hex_3a.hex_5d.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PLogCardLength
import Definitions.hex_33.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCurveDivVertical
import Definitions.hex_e4.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftBirationalAmple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2
noncomputable section
namespace CurveVerticalIndex
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
end CurveVerticalIndex
end
end GroundTheory.Heights₂.Heights.Targets


