-- Prove2me | Definitions.hex_0d.hex_3e.Def_row23_rh_supp_RHLowSlabEleventhCell11
-- name    : row23_rh_supp_RHLowSlabEleventhCell11
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-14T20:49:25.882388+00:00
-- url     : https://prove2.me/theorems/0d3ec948-326e-43b3-887e-1fa00c16d061
-- title:
--   Row 23 RH support: RHLowSlabEleventhCell11
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_ed.hex_ed.Def_row23_rh_supp_RHLowSlabEleventhPilot
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
noncomputable section
namespace RHLowSlabEleventhPilot
theorem cell11_checked : Arb4.cellOK slab 11 = true := by
  decide +kernel
end RHLowSlabEleventhPilot
#print axioms RHLowSlabEleventhPilot.cell11_checked


