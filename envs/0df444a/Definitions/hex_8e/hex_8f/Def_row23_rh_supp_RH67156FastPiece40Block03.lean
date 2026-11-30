-- Prove2me | Definitions.hex_8e.hex_8f.Def_row23_rh_supp_RH67156FastPiece40Block03
-- name    : row23_rh_supp_RH67156FastPiece40Block03
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T20:47:21.492658+00:00
-- url     : https://prove2.me/theorems/8e8f7a9e-0cbc-43da-b158-e5cbdb5235f6
-- title:
--   Row 23 RH support: RH67156FastPiece40Block03
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_0a.hex_7d.Def_row23_rh_supp_RH67156FastPiece40Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156FastPiece40

theorem transition03 : runO cfg oc 4000 state16 = state24 := by
  decide +kernel
end RH67156FastPiece40
#print axioms RH67156FastPiece40.transition03


