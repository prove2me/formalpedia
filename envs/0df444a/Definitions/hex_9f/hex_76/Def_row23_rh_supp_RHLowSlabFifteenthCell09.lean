-- Prove2me | Definitions.hex_9f.hex_76.Def_row23_rh_supp_RHLowSlabFifteenthCell09
-- name    : row23_rh_supp_RHLowSlabFifteenthCell09
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-16T06:32:09.951298+00:00
-- url     : https://prove2.me/theorems/9f76f6a7-87df-4228-a092-e1bc12f835b3
-- title:
--   Row 23 RH support: RHLowSlabFifteenthCell09
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_ff.hex_2a.Def_row23_rh_supp_RHLowSlabFifteenthPilot
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
noncomputable section
namespace RHLowSlabFifteenthPilot
theorem cell09_checked : Arb4.cellOK slab 9 = true := by
  decide +kernel
end RHLowSlabFifteenthPilot
#print axioms RHLowSlabFifteenthPilot.cell09_checked


