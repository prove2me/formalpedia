-- Prove2me | Definitions.hex_cc.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PCentreOverW
-- name    : GroundTheory_HeightsAndTheta_Heights_Intersections_PCentreOverW
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:31:17.157778+00:00
-- url     : https://prove2.me/theorems/cce1f810-da4a-57db-8730-e212d415b1fe
-- title:
--   PCentre Over W
-- statement:
--   Definitions and structural lemmas for PCentre Over W, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PCentreOverW.lean

import Mathlib
import Definitions.hex_5a.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StCentreOverW
import Definitions.hex_9b.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsMultiHomogOfPullWeight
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 PullbackElimination
namespace CentreOverW
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]
end CentreOverW
end GroundTheory.Heights₂.Heights.Inter


