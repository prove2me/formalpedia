-- Prove2me | Definitions.hex_6b.hex_8c.Def_row23_rh_supp_RHLowSlabTwentyThirdCell05
-- name    : row23_rh_supp_RHLowSlabTwentyThirdCell05
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T20:30:09.929892+00:00
-- url     : https://prove2.me/theorems/6b8c38c7-f191-4bf2-96bc-a5b4ebbeee19
-- title:
--   Row 23 RH support: RHLowSlabTwentyThirdCell05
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
theorem cell05_checked : Arb4.cellOK slab 5 = true := by
  decide +kernel
end RHLowSlabTwentyThirdPilot
#print axioms RHLowSlabTwentyThirdPilot.cell05_checked


