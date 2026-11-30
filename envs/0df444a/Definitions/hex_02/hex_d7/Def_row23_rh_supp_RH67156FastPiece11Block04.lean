-- Prove2me | Definitions.hex_02.hex_d7.Def_row23_rh_supp_RH67156FastPiece11Block04
-- name    : row23_rh_supp_RH67156FastPiece11Block04
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T21:13:30.87004+00:00
-- url     : https://prove2.me/theorems/02d7abf9-fc1e-4ddb-ad68-d7b58bc31718
-- title:
--   Row 23 RH support: RH67156FastPiece11Block04
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_8d.hex_ea.Def_row23_rh_supp_RH67156FastPiece11Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156FastPiece11

theorem transition04 : runO cfg oc 4000 state24 = state32 := by
  decide +kernel
end RH67156FastPiece11
#print axioms RH67156FastPiece11.transition04


