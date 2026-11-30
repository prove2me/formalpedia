-- Prove2me | Definitions.hex_e5.hex_05.Def_row23_rh_supp_RH66388FastPiece03Block06
-- name    : row23_rh_supp_RH66388FastPiece03Block06
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-13T22:22:56.185199+00:00
-- url     : https://prove2.me/theorems/e50578dd-7572-48dc-9199-901f82c77bd4
-- title:
--   Row 23 RH support: RH66388FastPiece03Block06
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_62.hex_ec.Def_row23_rh_supp_RH66388FastPiece03Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH66388FastPiece03

theorem transition06 : runO cfg oc 498 state38 = state39 := by
  decide +kernel
end RH66388FastPiece03
#print axioms RH66388FastPiece03.transition06


