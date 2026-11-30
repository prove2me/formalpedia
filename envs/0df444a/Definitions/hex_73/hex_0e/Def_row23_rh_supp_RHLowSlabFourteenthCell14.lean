-- Prove2me | Definitions.hex_73.hex_0e.Def_row23_rh_supp_RHLowSlabFourteenthCell14
-- name    : row23_rh_supp_RHLowSlabFourteenthCell14
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-16T06:29:56.567191+00:00
-- url     : https://prove2.me/theorems/730ef978-c944-4ec8-943e-dac6e6f66308
-- title:
--   Row 23 RH support: RHLowSlabFourteenthCell14
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_38.hex_a7.Def_row23_rh_supp_RHLowSlabFourteenthPilot
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
noncomputable section
namespace RHLowSlabFourteenthPilot
theorem cell14_checked : Arb4.cellOK slab 14 = true := by
  decide +kernel
end RHLowSlabFourteenthPilot
#print axioms RHLowSlabFourteenthPilot.cell14_checked


