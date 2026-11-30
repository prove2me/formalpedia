-- Prove2me | Definitions.hex_89.hex_ec.Def_row23_rh_supp_RH67156FastPiece15Block02
-- name    : row23_rh_supp_RH67156FastPiece15Block02
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T21:18:09.972877+00:00
-- url     : https://prove2.me/theorems/89ec7575-45bb-4ba7-876f-b66cad8ea8c1
-- title:
--   Row 23 RH support: RH67156FastPiece15Block02
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_19.hex_69.Def_row23_rh_supp_RH67156FastPiece15Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156FastPiece15

theorem transition02 : runO cfg oc 4000 state08 = state16 := by
  decide +kernel
end RH67156FastPiece15
#print axioms RH67156FastPiece15.transition02


