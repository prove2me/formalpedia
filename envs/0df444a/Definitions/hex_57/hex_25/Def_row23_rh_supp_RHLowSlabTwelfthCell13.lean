-- Prove2me | Definitions.hex_57.hex_25.Def_row23_rh_supp_RHLowSlabTwelfthCell13
-- name    : row23_rh_supp_RHLowSlabTwelfthCell13
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-14T20:54:16.88723+00:00
-- url     : https://prove2.me/theorems/57253ca7-31e4-425e-983a-f1629e4941ba
-- title:
--   Row 23 RH support: RHLowSlabTwelfthCell13
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_4a.hex_d0.Def_row23_rh_supp_RHLowSlabTwelfthPilot
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
noncomputable section
namespace RHLowSlabTwelfthPilot
theorem cell13_checked : Arb4.cellOK slab 13 = true := by
  decide +kernel
end RHLowSlabTwelfthPilot
#print axioms RHLowSlabTwelfthPilot.cell13_checked


