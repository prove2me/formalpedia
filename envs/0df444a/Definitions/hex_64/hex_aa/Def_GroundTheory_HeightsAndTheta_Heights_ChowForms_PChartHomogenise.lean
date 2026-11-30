-- Prove2me | Definitions.hex_64.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_PChartHomogenise
-- name    : GroundTheory_HeightsAndTheta_Heights_ChowForms_PChartHomogenise
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T23:54:55.120845+00:00
-- url     : https://prove2.me/theorems/64aa9b06-af43-45dc-a706-9f46265a277e
-- title:
--   PChart Homogenise
-- statement:
--   Definitions and structural lemmas for PChart Homogenise, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowForms/PChartHomogenise.lean

import Mathlib
import Definitions.hex_b6.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_StatementsChartMax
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
open MvPolynomial
noncomputable section
namespace ChartHomogenise
attribute [local instance] MvPolynomial.gradedAlgebra
variable {F : Type} [Field F] {n : ℕ}
end ChartHomogenise
end
end GroundTheory.Heights₂.Heights


