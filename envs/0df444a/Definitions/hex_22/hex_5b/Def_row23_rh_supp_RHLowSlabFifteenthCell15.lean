-- Prove2me | Definitions.hex_22.hex_5b.Def_row23_rh_supp_RHLowSlabFifteenthCell15
-- name    : row23_rh_supp_RHLowSlabFifteenthCell15
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-16T06:33:24.573193+00:00
-- url     : https://prove2.me/theorems/225b07e8-125b-4076-b472-181604850a73
-- title:
--   Row 23 RH support: RHLowSlabFifteenthCell15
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
theorem cell15_checked : Arb4.cellOK slab 15 = true := by
  decide +kernel
end RHLowSlabFifteenthPilot
#print axioms RHLowSlabFifteenthPilot.cell15_checked


