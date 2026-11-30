-- Prove2me | Definitions.hex_54.hex_c9.Def_row23_rh_supp_RHLowSlabSecondCell12
-- name    : row23_rh_supp_RHLowSlabSecondCell12
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-14T20:10:15.681361+00:00
-- url     : https://prove2.me/theorems/54c921ef-a71f-4890-8dd9-4f7515e5ca11
-- title:
--   Row 23 RH support: RHLowSlabSecondCell12
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_84.hex_44.Def_row23_rh_supp_RHLowSlabSecondPilot
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
noncomputable section
namespace RHLowSlabSecondPilot
theorem cell12_checked : Arb4.cellOK slab 12 = true := by
  decide +kernel
end RHLowSlabSecondPilot
#print axioms RHLowSlabSecondPilot.cell12_checked


