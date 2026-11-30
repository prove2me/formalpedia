-- Prove2me | Definitions.hex_bd.hex_27.Def_row23_rh_supp_RHLowSlabTenthCell03
-- name    : row23_rh_supp_RHLowSlabTenthCell03
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-14T20:43:39.471532+00:00
-- url     : https://prove2.me/theorems/bd278e07-5fc2-4465-9c1f-a67155e7fbe5
-- title:
--   Row 23 RH support: RHLowSlabTenthCell03
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_c1.hex_69.Def_row23_rh_supp_RHLowSlabTenthPilot
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
noncomputable section
namespace RHLowSlabTenthPilot
theorem cell03_checked : Arb4.cellOK slab 3 = true := by
  decide +kernel
end RHLowSlabTenthPilot
#print axioms RHLowSlabTenthPilot.cell03_checked


