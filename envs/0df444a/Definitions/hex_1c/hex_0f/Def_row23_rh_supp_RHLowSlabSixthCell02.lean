-- Prove2me | Definitions.hex_1c.hex_0f.Def_row23_rh_supp_RHLowSlabSixthCell02
-- name    : row23_rh_supp_RHLowSlabSixthCell02
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-14T20:28:43.372215+00:00
-- url     : https://prove2.me/theorems/1c0f5067-fa5b-4924-af4a-3c0a4806aeca
-- title:
--   Row 23 RH support: RHLowSlabSixthCell02
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_22.hex_19.Def_row23_rh_supp_RHLowSlabSixthPilot
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
noncomputable section
namespace RHLowSlabSixthPilot
theorem cell02_checked : Arb4.cellOK slab 2 = true := by
  decide +kernel
end RHLowSlabSixthPilot
#print axioms RHLowSlabSixthPilot.cell02_checked


