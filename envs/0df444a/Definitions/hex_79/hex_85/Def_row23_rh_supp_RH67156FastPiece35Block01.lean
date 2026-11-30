-- Prove2me | Definitions.hex_79.hex_85.Def_row23_rh_supp_RH67156FastPiece35Block01
-- name    : row23_rh_supp_RH67156FastPiece35Block01
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T21:42:45.185389+00:00
-- url     : https://prove2.me/theorems/79856afe-455f-4c68-bd90-fa69f47a97d2
-- title:
--   Row 23 RH support: RH67156FastPiece35Block01
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_f8.hex_bb.Def_row23_rh_supp_RH67156FastPiece35Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156FastPiece35

theorem transition01 : runO cfg oc 4000 state00 = state08 := by
  decide +kernel
end RH67156FastPiece35
#print axioms RH67156FastPiece35.transition01


