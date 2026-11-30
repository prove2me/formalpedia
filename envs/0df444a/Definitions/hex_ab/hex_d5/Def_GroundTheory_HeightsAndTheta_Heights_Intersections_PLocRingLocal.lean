-- Prove2me | Definitions.hex_ab.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PLocRingLocal
-- name    : GroundTheory_HeightsAndTheta_Heights_Intersections_PLocRingLocal
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T00:55:35.492614+00:00
-- url     : https://prove2.me/theorems/abd5a841-c75a-462b-8e6a-501ff8e9985a
-- title:
--   PLoc Ring Local
-- statement:
--   Definitions and structural lemmas for PLoc Ring Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PLocRingLocal.lean

import Mathlib
import Definitions.hex_c4.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StLocRingLocal
import Definitions.hex_ac.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StLocRingFrac
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AvoidRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
namespace LocRingLocal
set_option linter.unusedSectionVars false
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)]
end LocRingLocal
end
end GroundTheory.Heights₂.Heights.Inter


