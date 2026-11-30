-- Prove2me | Definitions.hex_42.hex_58.Def_row23_rh_supp_RHLowSlabTwentiethCell08
-- name    : row23_rh_supp_RHLowSlabTwentiethCell08
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T20:18:26.350055+00:00
-- url     : https://prove2.me/theorems/425884d3-cc02-42e3-9181-d4fac67fccbe
-- title:
--   Row 23 RH support: RHLowSlabTwentiethCell08
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_72.hex_d0.Def_row23_rh_supp_RHLowSlabTwentiethPilot
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
noncomputable section
namespace RHLowSlabTwentiethPilot
theorem cell08_checked : Arb4.cellOK slab 8 = true := by
  decide +kernel
end RHLowSlabTwentiethPilot
#print axioms RHLowSlabTwentiethPilot.cell08_checked


