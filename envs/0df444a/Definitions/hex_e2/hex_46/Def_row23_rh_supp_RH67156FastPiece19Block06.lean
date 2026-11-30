-- Prove2me | Definitions.hex_e2.hex_46.Def_row23_rh_supp_RH67156FastPiece19Block06
-- name    : row23_rh_supp_RH67156FastPiece19Block06
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T21:22:30.993391+00:00
-- url     : https://prove2.me/theorems/e2465142-f167-46e6-902e-be4919b2291c
-- title:
--   Row 23 RH support: RH67156FastPiece19Block06
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_65.hex_c0.Def_row23_rh_supp_RH67156FastPiece19Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156FastPiece19

theorem transition06 : runO cfg oc 498 state38 = state39 := by
  decide +kernel
end RH67156FastPiece19
#print axioms RH67156FastPiece19.transition06


