-- Prove2me | Definitions.hex_34.hex_ec.Def_row23_rh_supp_RHLowSlabSeventeenthCell02
-- name    : row23_rh_supp_RHLowSlabSeventeenthCell02
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-16T06:34:14.194423+00:00
-- url     : https://prove2.me/theorems/34ec7582-656a-4e97-9b0e-12e35c21798f
-- title:
--   Row 23 RH support: RHLowSlabSeventeenthCell02
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_5f.hex_bf.Def_row23_rh_supp_RHLowSlabSeventeenthPilot
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
noncomputable section
namespace RHLowSlabSeventeenthPilot
theorem cell02_checked : Arb4.cellOK slab 2 = true := by
  decide +kernel
end RHLowSlabSeventeenthPilot
#print axioms RHLowSlabSeventeenthPilot.cell02_checked


