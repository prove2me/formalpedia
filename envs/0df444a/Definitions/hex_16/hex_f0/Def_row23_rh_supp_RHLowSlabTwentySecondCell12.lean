-- Prove2me | Definitions.hex_16.hex_f0.Def_row23_rh_supp_RHLowSlabTwentySecondCell12
-- name    : row23_rh_supp_RHLowSlabTwentySecondCell12
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T20:28:07.540794+00:00
-- url     : https://prove2.me/theorems/16f03ff6-8420-47c1-b36a-acbb64db1d8c
-- title:
--   Row 23 RH support: RHLowSlabTwentySecondCell12
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_39.hex_a3.Def_row23_rh_supp_RHLowSlabTwentySecondPilot
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
noncomputable section
namespace RHLowSlabTwentySecondPilot
theorem cell12_checked : Arb4.cellOK slab 12 = true := by
  decide +kernel
end RHLowSlabTwentySecondPilot
#print axioms RHLowSlabTwentySecondPilot.cell12_checked


