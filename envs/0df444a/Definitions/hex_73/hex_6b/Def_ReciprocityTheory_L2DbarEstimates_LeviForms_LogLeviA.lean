-- Prove2me | Definitions.hex_73.hex_6b.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_LogLeviA
-- name    : ReciprocityTheory_L2DbarEstimates_LeviForms_LogLeviA
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T11:22:13.357652+00:00
-- url     : https://prove2.me/theorems/736bbb6c-43ec-451d-96e7-236cb2af4fbd
-- title:
--   Log Levi A
-- statement:
--   Definitions and structural lemmas for Log Levi A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/LeviForms/LogLeviA.lean

import Definitions.hex_e4.hex_bb.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_BergmanExistsStatement
import Definitions.hex_d2.hex_fd.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_TsupportDbSubset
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
noncomputable section
def llShift (c t : ℝ) : ℝ :=
  Real.smoothTransition ((t + 3 * c / 4) / (c / 4)) * (t + c) +
    (1 - Real.smoothTransition ((t + 3 * c / 4) / (c / 4)))
def llLog (c t : ℝ) : ℝ := Real.log (llShift c t)
end
end ReciprocityTheory.L2DbarEstimates.I


