-- Prove2me | Definitions.hex_d7.hex_22.Def_row23_rh_supp_RHLowSlabSecondCell08
-- name    : row23_rh_supp_RHLowSlabSecondCell08
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-14T20:09:23.778202+00:00
-- url     : https://prove2.me/theorems/d722099f-57b3-4971-a471-20c51e4c6fd7
-- title:
--   Row 23 RH support: RHLowSlabSecondCell08
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_84.hex_44.Def_row23_rh_supp_RHLowSlabSecondPilot
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
noncomputable section
namespace RHLowSlabSecondPilot
theorem cell08_checked : Arb4.cellOK slab 8 = true := by
  decide +kernel
end RHLowSlabSecondPilot
#print axioms RHLowSlabSecondPilot.cell08_checked


