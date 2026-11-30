-- Prove2me | Definitions.hex_65.hex_10.Def_row23_rh_supp_RHLowSlabSixthCell08
-- name    : row23_rh_supp_RHLowSlabSixthCell08
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-14T20:30:19.690351+00:00
-- url     : https://prove2.me/theorems/6510eb2a-8df1-48e2-a9fa-503008e954b4
-- title:
--   Row 23 RH support: RHLowSlabSixthCell08
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_22.hex_19.Def_row23_rh_supp_RHLowSlabSixthPilot
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
noncomputable section
namespace RHLowSlabSixthPilot
theorem cell08_checked : Arb4.cellOK slab 8 = true := by
  decide +kernel
end RHLowSlabSixthPilot
#print axioms RHLowSlabSixthPilot.cell08_checked


