-- Prove2me | Definitions.hex_07.hex_f7.Def_row23_rh_supp_RHLowSlabSixteenthCell14
-- name    : row23_rh_supp_RHLowSlabSixteenthCell14
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T20:07:26.680181+00:00
-- url     : https://prove2.me/theorems/07f7fe26-e6e8-4274-8b64-beaae43996ec
-- title:
--   Row 23 RH support: RHLowSlabSixteenthCell14
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_2d.hex_81.Def_row23_rh_supp_RHLowSlabSixteenthPilot
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
noncomputable section
namespace RHLowSlabSixteenthPilot
theorem cell14_checked : Arb4.cellOK slab 14 = true := by
  decide +kernel
end RHLowSlabSixteenthPilot
#print axioms RHLowSlabSixteenthPilot.cell14_checked


