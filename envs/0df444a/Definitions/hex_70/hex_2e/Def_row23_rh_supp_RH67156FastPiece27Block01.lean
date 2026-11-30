-- Prove2me | Definitions.hex_70.hex_2e.Def_row23_rh_supp_RH67156FastPiece27Block01
-- name    : row23_rh_supp_RH67156FastPiece27Block01
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T21:31:25.439462+00:00
-- url     : https://prove2.me/theorems/702e86de-fa74-4492-b1ed-19d465cc5041
-- title:
--   Row 23 RH support: RH67156FastPiece27Block01
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_e9.hex_14.Def_row23_rh_supp_RH67156FastPiece27Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156FastPiece27

theorem transition01 : runO cfg oc 4000 state00 = state08 := by
  decide +kernel
end RH67156FastPiece27
#print axioms RH67156FastPiece27.transition01


