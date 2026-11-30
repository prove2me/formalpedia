-- Prove2me | Definitions.hex_c0.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PRegCurvBound
-- name    : GroundTheory_HeightsAndTheta_Heights_Intersections_PRegCurvBound
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-25T06:06:11.032321+00:00
-- url     : https://prove2.me/theorems/c06eec75-55b8-435e-b1a4-a4f12ec7f8a5
-- title:
--   PReg Curv Bound
-- statement:
--   Definitions and structural lemmas for PReg Curv Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PRegCurvBound.lean

import Mathlib
import Definitions.hex_0e.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StRegCurvBound
import Definitions.hex_d3.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StTorusInvLevi
import Definitions.hex_68.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_RegularizedCurvature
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
open ReciprocityTheory.ChartRestriction.G.Geo Filter Topology InnerProductSpace Laplacian RegularizedCurvature MvPolynomial
end GroundTheory.Heights₂.Heights.Inter


