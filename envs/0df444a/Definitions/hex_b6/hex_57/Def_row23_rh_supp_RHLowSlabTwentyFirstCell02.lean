-- Prove2me | Definitions.hex_b6.hex_57.Def_row23_rh_supp_RHLowSlabTwentyFirstCell02
-- name    : row23_rh_supp_RHLowSlabTwentyFirstCell02
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T20:20:46.238346+00:00
-- url     : https://prove2.me/theorems/b657bbde-20c4-4623-9e98-506b493bcb17
-- title:
--   Row 23 RH support: RHLowSlabTwentyFirstCell02
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_17.hex_fb.Def_row23_rh_supp_RHLowSlabTwentyFirstPilot
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
noncomputable section
namespace RHLowSlabTwentyFirstPilot
theorem cell02_checked : Arb4.cellOK slab 2 = true := by
  decide +kernel
end RHLowSlabTwentyFirstPilot
#print axioms RHLowSlabTwentyFirstPilot.cell02_checked


