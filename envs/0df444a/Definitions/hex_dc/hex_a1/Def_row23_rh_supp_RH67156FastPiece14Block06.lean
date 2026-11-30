-- Prove2me | Definitions.hex_dc.hex_a1.Def_row23_rh_supp_RH67156FastPiece14Block06
-- name    : row23_rh_supp_RH67156FastPiece14Block06
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T21:17:50.927683+00:00
-- url     : https://prove2.me/theorems/dca1f146-788a-49c3-a45d-375ef20fe2da
-- title:
--   Row 23 RH support: RH67156FastPiece14Block06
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

theorem transition06 : runO cfg oc 498 state38 = state39 := by
  decide +kernel
end RH67156FastPiece14
#print axioms RH67156FastPiece14.transition06


