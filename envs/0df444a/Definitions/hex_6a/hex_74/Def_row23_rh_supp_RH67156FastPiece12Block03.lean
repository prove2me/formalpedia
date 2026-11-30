-- Prove2me | Definitions.hex_6a.hex_74.Def_row23_rh_supp_RH67156FastPiece12Block03
-- name    : row23_rh_supp_RH67156FastPiece12Block03
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T21:14:50.361852+00:00
-- url     : https://prove2.me/theorems/6a747a91-4750-49f7-86f2-a07080bd3905
-- title:
--   Row 23 RH support: RH67156FastPiece12Block03
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_e4.hex_5b.Def_row23_rh_supp_RH67156FastPiece12Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156FastPiece12

theorem transition03 : runO cfg oc 4000 state16 = state24 := by
  decide +kernel
end RH67156FastPiece12
#print axioms RH67156FastPiece12.transition03


