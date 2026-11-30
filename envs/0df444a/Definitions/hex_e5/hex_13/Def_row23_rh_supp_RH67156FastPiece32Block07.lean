-- Prove2me | Definitions.hex_e5.hex_13.Def_row23_rh_supp_RH67156FastPiece32Block07
-- name    : row23_rh_supp_RH67156FastPiece32Block07
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T21:39:36.637648+00:00
-- url     : https://prove2.me/theorems/e51336cb-5e4c-4983-8a06-cf7224d385b9
-- title:
--   Row 23 RH support: RH67156FastPiece32Block07
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_62.hex_37.Def_row23_rh_supp_RH67156FastPiece32Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156FastPiece32

theorem transition07 : runO cfg oc 1 state39 = state40 := by
  decide +kernel
end RH67156FastPiece32
#print axioms RH67156FastPiece32.transition07


