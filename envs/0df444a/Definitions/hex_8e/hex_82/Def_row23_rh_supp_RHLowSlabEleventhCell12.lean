-- Prove2me | Definitions.hex_8e.hex_82.Def_row23_rh_supp_RHLowSlabEleventhCell12
-- name    : row23_rh_supp_RHLowSlabEleventhCell12
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-14T20:49:53.430808+00:00
-- url     : https://prove2.me/theorems/8e82876c-d67f-4cce-9564-bd38ccf51fb2
-- title:
--   Row 23 RH support: RHLowSlabEleventhCell12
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
theorem cell12_checked : Arb4.cellOK slab 12 = true := by
  decide +kernel
end RHLowSlabEleventhPilot
#print axioms RHLowSlabEleventhPilot.cell12_checked


