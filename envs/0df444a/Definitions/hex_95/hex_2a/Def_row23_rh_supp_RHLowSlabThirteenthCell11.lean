-- Prove2me | Definitions.hex_95.hex_2a.Def_row23_rh_supp_RHLowSlabThirteenthCell11
-- name    : row23_rh_supp_RHLowSlabThirteenthCell11
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-14T20:58:04.024681+00:00
-- url     : https://prove2.me/theorems/952ac6b6-a0a6-4ebf-9389-68672f36d605
-- title:
--   Row 23 RH support: RHLowSlabThirteenthCell11
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_aa.hex_1b.Def_row23_rh_supp_RHLowSlabThirteenthPilot
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
noncomputable section
namespace RHLowSlabThirteenthPilot
theorem cell11_checked : Arb4.cellOK slab 11 = true := by
  decide +kernel
end RHLowSlabThirteenthPilot
#print axioms RHLowSlabThirteenthPilot.cell11_checked


