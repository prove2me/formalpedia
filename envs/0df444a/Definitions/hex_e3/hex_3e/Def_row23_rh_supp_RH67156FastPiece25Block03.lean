-- Prove2me | Definitions.hex_e3.hex_3e.Def_row23_rh_supp_RH67156FastPiece25Block03
-- name    : row23_rh_supp_RH67156FastPiece25Block03
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T21:28:54.838539+00:00
-- url     : https://prove2.me/theorems/e33edfe4-d9f2-45c2-a2b1-b64475772881
-- title:
--   Row 23 RH support: RH67156FastPiece25Block03
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_fa.hex_1b.Def_row23_rh_supp_RH67156FastPiece25Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156FastPiece25

theorem transition03 : runO cfg oc 4000 state16 = state24 := by
  decide +kernel
end RH67156FastPiece25
#print axioms RH67156FastPiece25.transition03


