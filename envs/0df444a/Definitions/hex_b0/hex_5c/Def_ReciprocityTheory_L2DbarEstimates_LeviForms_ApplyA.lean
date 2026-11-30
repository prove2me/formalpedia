-- Prove2me | Definitions.hex_b0.hex_5c.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_ApplyA
-- name    : ReciprocityTheory_L2DbarEstimates_LeviForms_ApplyA
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T11:22:46.852373+00:00
-- url     : https://prove2.me/theorems/b05c9271-89f5-4750-bc3d-38b185f86259
-- title:
--   Apply A
-- statement:
--   Definitions and structural lemmas for Apply A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/LeviForms/ApplyA.lean

import Definitions.hex_e4.hex_bb.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_BergmanExistsStatement
import Definitions.hex_83.hex_f9.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_Imports
import Definitions.hex_26.hex_02.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_ExistsChartPartition
import Definitions.hex_7c.hex_9e.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_IntegralFderivApplyEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ReciprocityTheory.L2DbarEstimates.I
open MeasureTheory Metric Filter Topology
open scoped ENNReal ContDiff
end ReciprocityTheory.L2DbarEstimates.I


