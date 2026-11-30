-- Prove2me | Definitions.hex_1f.hex_5d.Def_row23_rh_supp_RHLowSlabWideCell14
-- name    : row23_rh_supp_RHLowSlabWideCell14
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-14T20:05:34.296444+00:00
-- url     : https://prove2.me/theorems/1f5dbeac-f076-49e8-972d-b9ff8f5f2f4e
-- title:
--   Row 23 RH support: RHLowSlabWideCell14
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_0b.hex_f7.Def_row23_rh_supp_RHLowSlabWideAboveTwoPiPilot
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
noncomputable section
namespace RHLowSlabWideAboveTwoPiPilot
theorem cell14_checked : Arb4.cellOK slab 14 = true := by
  decide +kernel
end RHLowSlabWideAboveTwoPiPilot
#print axioms RHLowSlabWideAboveTwoPiPilot.cell14_checked


