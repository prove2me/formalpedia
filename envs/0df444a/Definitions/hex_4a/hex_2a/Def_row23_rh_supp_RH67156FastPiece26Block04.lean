-- Prove2me | Definitions.hex_4a.hex_2a.Def_row23_rh_supp_RH67156FastPiece26Block04
-- name    : row23_rh_supp_RH67156FastPiece26Block04
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T21:30:37.096833+00:00
-- url     : https://prove2.me/theorems/4a2a00e5-63ae-4673-9332-1b9a00f9d6cf
-- title:
--   Row 23 RH support: RH67156FastPiece26Block04
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_d4.hex_10.Def_row23_rh_supp_RH67156FastPiece26Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156FastPiece26

theorem transition04 : runO cfg oc 4000 state24 = state32 := by
  decide +kernel
end RH67156FastPiece26
#print axioms RH67156FastPiece26.transition04


