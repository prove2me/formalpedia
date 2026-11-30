-- Prove2me | Definitions.hex_77.hex_b6.Def_row23_rh_supp_RH67156FastPiece14Block01
-- name    : row23_rh_supp_RH67156FastPiece14Block01
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T21:17:02.728439+00:00
-- url     : https://prove2.me/theorems/77b6b8ab-7e5a-449f-a2a4-7228a8d24224
-- title:
--   Row 23 RH support: RH67156FastPiece14Block01
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_d8.hex_c2.Def_row23_rh_supp_RH67156FastPiece14Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156FastPiece14

theorem transition01 : runO cfg oc 4000 state00 = state08 := by
  decide +kernel
end RH67156FastPiece14
#print axioms RH67156FastPiece14.transition01


