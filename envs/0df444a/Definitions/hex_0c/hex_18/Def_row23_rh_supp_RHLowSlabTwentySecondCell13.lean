-- Prove2me | Definitions.hex_0c.hex_18.Def_row23_rh_supp_RHLowSlabTwentySecondCell13
-- name    : row23_rh_supp_RHLowSlabTwentySecondCell13
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T20:28:00.080869+00:00
-- url     : https://prove2.me/theorems/0c1809a0-1f7b-407b-a4b9-e0d7f549d929
-- title:
--   Row 23 RH support: RHLowSlabTwentySecondCell13
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_39.hex_a3.Def_row23_rh_supp_RHLowSlabTwentySecondPilot
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
noncomputable section
namespace RHLowSlabTwentySecondPilot
theorem cell13_checked : Arb4.cellOK slab 13 = true := by
  decide +kernel
end RHLowSlabTwentySecondPilot
#print axioms RHLowSlabTwentySecondPilot.cell13_checked


