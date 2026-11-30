-- Prove2me | Definitions.hex_d6.hex_d0.Def_row23_rh_supp_RH67156FastPiece39Block03
-- name    : row23_rh_supp_RH67156FastPiece39Block03
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T21:49:20.515235+00:00
-- url     : https://prove2.me/theorems/d6d08d85-e7af-4376-8040-8a6c4ef0cabe
-- title:
--   Row 23 RH support: RH67156FastPiece39Block03
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_09.hex_63.Def_row23_rh_supp_RH67156FastPiece39Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156FastPiece39

theorem transition03 : runO cfg oc 4000 state16 = state24 := by
  decide +kernel
end RH67156FastPiece39
#print axioms RH67156FastPiece39.transition03


