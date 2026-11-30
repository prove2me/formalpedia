-- Prove2me | Definitions.hex_15.hex_d7.Def_row23_rh_supp_RH67156FastPiece36Block02
-- name    : row23_rh_supp_RH67156FastPiece36Block02
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T21:44:42.019178+00:00
-- url     : https://prove2.me/theorems/15d7613e-64d4-424f-ad96-2e1cfb7e050b
-- title:
--   Row 23 RH support: RH67156FastPiece36Block02
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_df.hex_02.Def_row23_rh_supp_RH67156FastPiece36Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156FastPiece36

theorem transition02 : runO cfg oc 4000 state08 = state16 := by
  decide +kernel
end RH67156FastPiece36
#print axioms RH67156FastPiece36.transition02


