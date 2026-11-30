-- Prove2me | Definitions.hex_e2.hex_03.Def_row23_rh_supp_RHLowSlabEighteenthCell12
-- name    : row23_rh_supp_RHLowSlabEighteenthCell12
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T20:12:25.734796+00:00
-- url     : https://prove2.me/theorems/e2031d6f-03ee-4e5b-aee8-724486fbb262
-- title:
--   Row 23 RH support: RHLowSlabEighteenthCell12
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
theorem cell12_checked : Arb4.cellOK slab 12 = true := by
  decide +kernel
end RHLowSlabEighteenthPilot
#print axioms RHLowSlabEighteenthPilot.cell12_checked


