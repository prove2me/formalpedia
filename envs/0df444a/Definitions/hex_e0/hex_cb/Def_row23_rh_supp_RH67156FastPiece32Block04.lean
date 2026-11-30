-- Prove2me | Definitions.hex_e0.hex_cb.Def_row23_rh_supp_RH67156FastPiece32Block04
-- name    : row23_rh_supp_RH67156FastPiece32Block04
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T21:39:07.417382+00:00
-- url     : https://prove2.me/theorems/e0cb38e3-01e3-4d89-9fc1-03a9d252c67c
-- title:
--   Row 23 RH support: RH67156FastPiece32Block04
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_62.hex_37.Def_row23_rh_supp_RH67156FastPiece32Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156FastPiece32

theorem transition04 : runO cfg oc 4000 state24 = state32 := by
  decide +kernel
end RH67156FastPiece32
#print axioms RH67156FastPiece32.transition04


