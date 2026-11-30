-- Prove2me | Definitions.hex_62.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PYPlusSmall
-- name    : GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PYPlusSmall
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T23:56:49.210743+00:00
-- url     : https://prove2.me/theorems/621e929b-4d0e-47ac-b88c-f2051afc3c85
-- title:
--   PYPlus Small
-- statement:
--   Definitions and structural lemmas for PYPlus Small, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/PYPlusSmall.lean

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open MvPolynomial ReciprocityTheory.ChartRestriction.G
noncomputable section
namespace YPlusSmall
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
end YPlusSmall
end
end GroundTheory.Heights₂.Heights


