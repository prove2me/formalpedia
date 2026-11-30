-- Prove2me | Definitions.hex_8e.hex_a6.Def_row23_rh_supp_RHLowSlabEleventhCell01
-- name    : row23_rh_supp_RHLowSlabEleventhCell01
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-14T20:46:36.56586+00:00
-- url     : https://prove2.me/theorems/8ea600b3-be5d-49e4-99ad-61267b32a8c9
-- title:
--   Row 23 RH support: RHLowSlabEleventhCell01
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
theorem cell01_checked : Arb4.cellOK slab 1 = true := by
  decide +kernel
end RHLowSlabEleventhPilot
#print axioms RHLowSlabEleventhPilot.cell01_checked


