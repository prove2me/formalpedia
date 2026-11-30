-- Prove2me | Definitions.hex_87.hex_cb.Def_row23_rh_supp_RH67156FastPiece11Block06
-- name    : row23_rh_supp_RH67156FastPiece11Block06
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T21:13:51.882184+00:00
-- url     : https://prove2.me/theorems/87cb1bac-1edd-40df-a5ee-08d9cba5334c
-- title:
--   Row 23 RH support: RH67156FastPiece11Block06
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

theorem transition06 : runO cfg oc 498 state38 = state39 := by
  decide +kernel
end RH67156FastPiece11
#print axioms RH67156FastPiece11.transition06


