-- Prove2me | Definitions.hex_b6.hex_19.Def_row23_rh_supp_RHLowSlabSecondCell02
-- name    : row23_rh_supp_RHLowSlabSecondCell02
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-14T20:07:49.059515+00:00
-- url     : https://prove2.me/theorems/b61995cc-3b88-4f44-b719-f1ce78da9e4f
-- title:
--   Row 23 RH support: RHLowSlabSecondCell02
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
theorem cell02_checked : Arb4.cellOK slab 2 = true := by
  decide +kernel
end RHLowSlabSecondPilot
#print axioms RHLowSlabSecondPilot.cell02_checked


