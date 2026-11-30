-- Prove2me | Definitions.hex_c2.hex_4c.Def_row23_rh_supp_RHLowSlabSeventhCell13
-- name    : row23_rh_supp_RHLowSlabSeventhCell13
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-14T20:34:27.251859+00:00
-- url     : https://prove2.me/theorems/c24cc673-553b-4805-ab3c-56cae457c102
-- title:
--   Row 23 RH support: RHLowSlabSeventhCell13
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_2e.hex_a4.Def_row23_rh_supp_RHLowSlabSeventhPilot
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
noncomputable section
namespace RHLowSlabSeventhPilot
theorem cell13_checked : Arb4.cellOK slab 13 = true := by
  decide +kernel
end RHLowSlabSeventhPilot
#print axioms RHLowSlabSeventhPilot.cell13_checked


