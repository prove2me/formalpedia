-- Prove2me | Definitions.hex_6e.hex_1e.Def_row23_rh_supp_RH67156FastPiece32Block02
-- name    : row23_rh_supp_RH67156FastPiece32Block02
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T21:38:42.863878+00:00
-- url     : https://prove2.me/theorems/6e1e4496-19bc-4abb-a05c-f0cbf80d9847
-- title:
--   Row 23 RH support: RH67156FastPiece32Block02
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

theorem transition02 : runO cfg oc 4000 state08 = state16 := by
  decide +kernel
end RH67156FastPiece32
#print axioms RH67156FastPiece32.transition02


