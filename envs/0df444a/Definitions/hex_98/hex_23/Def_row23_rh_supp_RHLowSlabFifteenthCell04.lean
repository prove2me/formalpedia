-- Prove2me | Definitions.hex_98.hex_23.Def_row23_rh_supp_RHLowSlabFifteenthCell04
-- name    : row23_rh_supp_RHLowSlabFifteenthCell04
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-16T06:31:20.075439+00:00
-- url     : https://prove2.me/theorems/9823a688-13fd-4cfb-b1fe-ea86dc7e3b5c
-- title:
--   Row 23 RH support: RHLowSlabFifteenthCell04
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
theorem cell04_checked : Arb4.cellOK slab 4 = true := by
  decide +kernel
end RHLowSlabFifteenthPilot
#print axioms RHLowSlabFifteenthPilot.cell04_checked


