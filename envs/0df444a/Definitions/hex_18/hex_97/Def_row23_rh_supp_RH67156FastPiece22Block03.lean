-- Prove2me | Definitions.hex_18.hex_97.Def_row23_rh_supp_RH67156FastPiece22Block03
-- name    : row23_rh_supp_RH67156FastPiece22Block03
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T21:25:30.451926+00:00
-- url     : https://prove2.me/theorems/1897aa7f-fda8-40bb-bd20-9a961ac9406e
-- title:
--   Row 23 RH support: RH67156FastPiece22Block03
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_bd.hex_f0.Def_row23_rh_supp_RH67156FastPiece22Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156FastPiece22

theorem transition03 : runO cfg oc 4000 state16 = state24 := by
  decide +kernel
end RH67156FastPiece22
#print axioms RH67156FastPiece22.transition03


