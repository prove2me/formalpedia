-- Prove2me | Definitions.hex_d5.hex_16.Def_row23_rh_supp_RH67156FastPiece23Block03
-- name    : row23_rh_supp_RH67156FastPiece23Block03
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T21:26:24.424991+00:00
-- url     : https://prove2.me/theorems/d516737c-eb60-4c64-9cd3-1bf05492e57c
-- title:
--   Row 23 RH support: RH67156FastPiece23Block03
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_f7.hex_b0.Def_row23_rh_supp_RH67156FastPiece23Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156FastPiece23

theorem transition03 : runO cfg oc 4000 state16 = state24 := by
  decide +kernel
end RH67156FastPiece23
#print axioms RH67156FastPiece23.transition03


