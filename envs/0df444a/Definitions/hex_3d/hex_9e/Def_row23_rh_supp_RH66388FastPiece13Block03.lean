-- Prove2me | Definitions.hex_3d.hex_9e.Def_row23_rh_supp_RH66388FastPiece13Block03
-- name    : row23_rh_supp_RH66388FastPiece13Block03
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-13T22:28:18.836084+00:00
-- url     : https://prove2.me/theorems/3d9e43df-d7a0-4ed4-9c9e-825cc3585292
-- title:
--   Row 23 RH support: RH66388FastPiece13Block03
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_1e.hex_9b.Def_row23_rh_supp_RH66388FastPiece13Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH66388FastPiece13

theorem transition03 : runO cfg oc 4000 state16 = state24 := by
  decide +kernel
end RH66388FastPiece13
#print axioms RH66388FastPiece13.transition03


