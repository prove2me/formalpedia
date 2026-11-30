-- Prove2me | Definitions.hex_f5.hex_49.Def_row23_rh_supp_RHLowSlabTwentySecondCell11
-- name    : row23_rh_supp_RHLowSlabTwentySecondCell11
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T20:27:40.212613+00:00
-- url     : https://prove2.me/theorems/f54941f1-df8c-4f5a-adf5-b9c50d04b5a9
-- title:
--   Row 23 RH support: RHLowSlabTwentySecondCell11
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
theorem cell11_checked : Arb4.cellOK slab 11 = true := by
  decide +kernel
end RHLowSlabTwentySecondPilot
#print axioms RHLowSlabTwentySecondPilot.cell11_checked


