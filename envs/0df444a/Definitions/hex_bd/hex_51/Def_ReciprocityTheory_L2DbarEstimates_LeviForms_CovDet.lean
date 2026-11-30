-- Prove2me | Definitions.hex_bd.hex_51.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_CovDet
-- name    : ReciprocityTheory_L2DbarEstimates_LeviForms_CovDet
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T11:24:06.284328+00:00
-- url     : https://prove2.me/theorems/bd518d33-534e-4596-ab51-8bf897f4761b
-- title:
--   Cov Det
-- statement:
--   Definitions and structural lemmas for Cov Det, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/LeviForms/CovDet.lean

import Definitions.hex_e4.hex_bb.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_BergmanExistsStatement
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
open MeasureTheory Metric Filter Topology
open scoped ENNReal ContDiff
end ReciprocityTheory.L2DbarEstimates.I


