-- Prove2me | Definitions.hex_d9.hex_b4.Def_row23_rh_supp_RH67156FastPiece00Block07
-- name    : row23_rh_supp_RH67156FastPiece00Block07
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T20:45:57.533512+00:00
-- url     : https://prove2.me/theorems/d9b41628-695b-429c-a5d9-2b6cf375479e
-- title:
--   Row 23 RH support: RH67156FastPiece00Block07
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_90.hex_82.Def_row23_rh_supp_RH67156FastPiece00Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156FastPiece00

theorem transition07 : runO cfg oc 1 state39 = state40 := by
  decide +kernel
end RH67156FastPiece00
#print axioms RH67156FastPiece00.transition07


