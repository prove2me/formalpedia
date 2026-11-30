-- Prove2me | Definitions.hex_5d.hex_71.Def_row23_rh_supp_RHLowSlabThirteenthCell06
-- name    : row23_rh_supp_RHLowSlabThirteenthCell06
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-14T20:56:51.555551+00:00
-- url     : https://prove2.me/theorems/5d71329b-7a8d-4531-8f8c-6a4e574f752a
-- title:
--   Row 23 RH support: RHLowSlabThirteenthCell06
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_aa.hex_1b.Def_row23_rh_supp_RHLowSlabThirteenthPilot
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
noncomputable section
namespace RHLowSlabThirteenthPilot
theorem cell06_checked : Arb4.cellOK slab 6 = true := by
  decide +kernel
end RHLowSlabThirteenthPilot
#print axioms RHLowSlabThirteenthPilot.cell06_checked


