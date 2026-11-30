-- Prove2me | Definitions.hex_09.hex_b3.Def_row23_rh_supp_RHLowSlabEighteenthCell11
-- name    : row23_rh_supp_RHLowSlabEighteenthCell11
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T20:12:27.642405+00:00
-- url     : https://prove2.me/theorems/09b3144d-d1b4-450d-ad21-aa28d7ba54d0
-- title:
--   Row 23 RH support: RHLowSlabEighteenthCell11
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_67.hex_e7.Def_row23_rh_supp_RHLowSlabEighteenthPilot
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
noncomputable section
namespace RHLowSlabEighteenthPilot
theorem cell11_checked : Arb4.cellOK slab 11 = true := by
  decide +kernel
end RHLowSlabEighteenthPilot
#print axioms RHLowSlabEighteenthPilot.cell11_checked


