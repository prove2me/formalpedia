-- Prove2me | Definitions.hex_09.hex_93.Def_row23_rh_supp_RHLowSlabTwentyFirstCell15
-- name    : row23_rh_supp_RHLowSlabTwentyFirstCell15
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T20:24:11.458164+00:00
-- url     : https://prove2.me/theorems/09938379-3412-4187-b552-e7afcbb7bbf2
-- title:
--   Row 23 RH support: RHLowSlabTwentyFirstCell15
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
theorem cell15_checked : Arb4.cellOK slab 15 = true := by
  decide +kernel
end RHLowSlabTwentyFirstPilot
#print axioms RHLowSlabTwentyFirstPilot.cell15_checked


