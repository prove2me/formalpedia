-- Prove2me | Definitions.hex_32.hex_96.Def_row23_rh_supp_RHLowSlabSeventeenthCell10
-- name    : row23_rh_supp_RHLowSlabSeventeenthCell10
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T20:09:24.792212+00:00
-- url     : https://prove2.me/theorems/3296ac88-18aa-4325-829c-6d5e3245f36c
-- title:
--   Row 23 RH support: RHLowSlabSeventeenthCell10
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
theorem cell10_checked : Arb4.cellOK slab 10 = true := by
  decide +kernel
end RHLowSlabSeventeenthPilot
#print axioms RHLowSlabSeventeenthPilot.cell10_checked


