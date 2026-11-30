-- Prove2me | Definitions.hex_ba.hex_0e.Def_row23_rh_supp_RH67156FastPiece09Block06
-- name    : row23_rh_supp_RH67156FastPiece09Block06
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T21:11:13.661496+00:00
-- url     : https://prove2.me/theorems/ba0e1b48-9f55-4444-9782-6757d6b102d4
-- title:
--   Row 23 RH support: RH67156FastPiece09Block06
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_38.hex_0e.Def_row23_rh_supp_RH67156FastPiece09Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156FastPiece09

theorem transition06 : runO cfg oc 498 state38 = state39 := by
  decide +kernel
end RH67156FastPiece09
#print axioms RH67156FastPiece09.transition06


