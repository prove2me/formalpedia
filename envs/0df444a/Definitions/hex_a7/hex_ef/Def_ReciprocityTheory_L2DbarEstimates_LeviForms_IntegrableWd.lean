-- Prove2me | Definitions.hex_a7.hex_ef.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_IntegrableWd
-- name    : ReciprocityTheory_L2DbarEstimates_LeviForms_IntegrableWd
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T11:34:04.328308+00:00
-- url     : https://prove2.me/theorems/a7ef4333-09d7-4b6c-b940-c3ef516fd5eb
-- title:
--   Integrable Wd
-- statement:
--   Definitions and structural lemmas for Integrable Wd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/LeviForms/IntegrableWd.lean

import Definitions.hex_61.hex_ee.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_DetUpdateColEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
namespace ReciprocityTheory.L2DbarEstimates.I
open MeasureTheory Metric Filter Topology Set
open scoped ENNReal ContDiff
noncomputable section
namespace MongeAmpereIntegrability
variable {n : ℕ}
end MongeAmpereIntegrability
end
end ReciprocityTheory.L2DbarEstimates.I


