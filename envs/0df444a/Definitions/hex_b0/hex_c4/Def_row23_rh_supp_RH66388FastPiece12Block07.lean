-- Prove2me | Definitions.hex_b0.hex_c4.Def_row23_rh_supp_RH66388FastPiece12Block07
-- name    : row23_rh_supp_RH66388FastPiece12Block07
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-13T22:28:06.151202+00:00
-- url     : https://prove2.me/theorems/b0c454be-5d46-412b-876b-8ff409ac8b21
-- title:
--   Row 23 RH support: RH66388FastPiece12Block07
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_a6.hex_8c.Def_row23_rh_supp_RH66388FastPiece12Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH66388FastPiece12

theorem transition07 : runO cfg oc 1 state39 = state40 := by
  decide +kernel
end RH66388FastPiece12
#print axioms RH66388FastPiece12.transition07


