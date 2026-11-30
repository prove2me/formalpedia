-- Prove2me | Definitions.hex_b4.hex_c2.Def_row23_rh_supp_RH67156FastPiece37Block04
-- name    : row23_rh_supp_RH67156FastPiece37Block04
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T21:46:23.883839+00:00
-- url     : https://prove2.me/theorems/b4c20b61-aa5f-429a-ba92-95ee4c469bec
-- title:
--   Row 23 RH support: RH67156FastPiece37Block04
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_d9.hex_99.Def_row23_rh_supp_RH67156FastPiece37Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156FastPiece37

theorem transition04 : runO cfg oc 4000 state24 = state32 := by
  decide +kernel
end RH67156FastPiece37
#print axioms RH67156FastPiece37.transition04


