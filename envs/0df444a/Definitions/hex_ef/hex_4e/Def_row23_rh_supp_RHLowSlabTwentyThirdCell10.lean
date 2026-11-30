-- Prove2me | Definitions.hex_ef.hex_4e.Def_row23_rh_supp_RHLowSlabTwentyThirdCell10
-- name    : row23_rh_supp_RHLowSlabTwentyThirdCell10
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T20:31:34.25389+00:00
-- url     : https://prove2.me/theorems/ef4ef8e8-3801-4397-a0fc-d96700205588
-- title:
--   Row 23 RH support: RHLowSlabTwentyThirdCell10
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_7a.hex_ae.Def_row23_rh_supp_RHLowSlabTwentyThirdPilot
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
noncomputable section
namespace RHLowSlabTwentyThirdPilot
theorem cell10_checked : Arb4.cellOK slab 10 = true := by
  decide +kernel
end RHLowSlabTwentyThirdPilot
#print axioms RHLowSlabTwentyThirdPilot.cell10_checked


