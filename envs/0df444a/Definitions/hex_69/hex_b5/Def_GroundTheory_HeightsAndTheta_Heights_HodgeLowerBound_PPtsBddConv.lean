-- Prove2me | Definitions.hex_69.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PPtsBddConv
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PPtsBddConv
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T14:15:38.474611+00:00
-- url     : https://prove2.me/theorems/69b5b3ad-c676-5736-800c-b324b4a704e8
-- title:
--   PPts Bdd Conv
-- statement:
--   Definitions and structural lemmas for PPts Bdd Conv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PPtsBddConv.lean

import Mathlib
import Definitions.hex_aa.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPtsBddConv
import Definitions.hex_43.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StPtsAbsIntegrable
import Definitions.hex_fb.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PtsSumMeasurableA
import Definitions.hex_56.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PtsSumMeasurableWeightA
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_4d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFib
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
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
end GroundTheory.Heights₂.Heights.LowerBoundFree


