-- Prove2me | Definitions.hex_c9.hex_c0.Def_row23_rh_supp_RHLowSlabSeventeenthCell08
-- name    : row23_rh_supp_RHLowSlabSeventeenthCell08
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T20:08:34.76309+00:00
-- url     : https://prove2.me/theorems/c9c0d60e-fccc-4c7b-ab64-4ba39ab4ba5a
-- title:
--   Row 23 RH support: RHLowSlabSeventeenthCell08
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
theorem cell08_checked : Arb4.cellOK slab 8 = true := by
  decide +kernel
end RHLowSlabSeventeenthPilot
#print axioms RHLowSlabSeventeenthPilot.cell08_checked


