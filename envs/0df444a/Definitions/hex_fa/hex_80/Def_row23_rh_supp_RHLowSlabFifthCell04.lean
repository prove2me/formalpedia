-- Prove2me | Definitions.hex_fa.hex_80.Def_row23_rh_supp_RHLowSlabFifthCell04
-- name    : row23_rh_supp_RHLowSlabFifthCell04
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-14T20:24:05.055922+00:00
-- url     : https://prove2.me/theorems/fa8036c7-dfd6-4738-9a99-3e498655e713
-- title:
--   Row 23 RH support: RHLowSlabFifthCell04
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_59.hex_86.Def_row23_rh_supp_RHLowSlabFifthPilot
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
noncomputable section
namespace RHLowSlabFifthPilot
theorem cell04_checked : Arb4.cellOK slab 4 = true := by
  decide +kernel
end RHLowSlabFifthPilot
#print axioms RHLowSlabFifthPilot.cell04_checked


