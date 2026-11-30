-- Prove2me | Definitions.hex_d2.hex_a2.Def_row23_rh_supp_RHLowSlabTwentyFirstCell08
-- name    : row23_rh_supp_RHLowSlabTwentyFirstCell08
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T20:22:37.808516+00:00
-- url     : https://prove2.me/theorems/d2a2d4df-5048-459c-930f-de5943e79674
-- title:
--   Row 23 RH support: RHLowSlabTwentyFirstCell08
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
theorem cell08_checked : Arb4.cellOK slab 8 = true := by
  decide +kernel
end RHLowSlabTwentyFirstPilot
#print axioms RHLowSlabTwentyFirstPilot.cell08_checked


