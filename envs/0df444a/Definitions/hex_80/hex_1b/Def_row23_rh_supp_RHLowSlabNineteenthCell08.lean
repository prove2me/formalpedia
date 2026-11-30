-- Prove2me | Definitions.hex_80.hex_1b.Def_row23_rh_supp_RHLowSlabNineteenthCell08
-- name    : row23_rh_supp_RHLowSlabNineteenthCell08
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T20:15:22.746742+00:00
-- url     : https://prove2.me/theorems/801b5afd-a590-4b62-bbe7-160ad42301b2
-- title:
--   Row 23 RH support: RHLowSlabNineteenthCell08
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_7b.hex_a1.Def_row23_rh_supp_RHLowSlabNineteenthPilot
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
noncomputable section
namespace RHLowSlabNineteenthPilot
theorem cell08_checked : Arb4.cellOK slab 8 = true := by
  decide +kernel
end RHLowSlabNineteenthPilot
#print axioms RHLowSlabNineteenthPilot.cell08_checked


