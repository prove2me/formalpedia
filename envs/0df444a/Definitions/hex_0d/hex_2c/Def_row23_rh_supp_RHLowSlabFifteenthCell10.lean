-- Prove2me | Definitions.hex_0d.hex_2c.Def_row23_rh_supp_RHLowSlabFifteenthCell10
-- name    : row23_rh_supp_RHLowSlabFifteenthCell10
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-16T06:32:30.369981+00:00
-- url     : https://prove2.me/theorems/0d2c7b53-b851-4195-ab46-ee3db392ce37
-- title:
--   Row 23 RH support: RHLowSlabFifteenthCell10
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
theorem cell10_checked : Arb4.cellOK slab 10 = true := by
  decide +kernel
end RHLowSlabFifteenthPilot
#print axioms RHLowSlabFifteenthPilot.cell10_checked


