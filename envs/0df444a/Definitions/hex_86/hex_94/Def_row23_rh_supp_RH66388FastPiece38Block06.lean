-- Prove2me | Definitions.hex_86.hex_94.Def_row23_rh_supp_RH66388FastPiece38Block06
-- name    : row23_rh_supp_RH66388FastPiece38Block06
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-13T22:38:53.890837+00:00
-- url     : https://prove2.me/theorems/8694dd7c-6767-448d-9fb3-a35a906199a8
-- title:
--   Row 23 RH support: RH66388FastPiece38Block06
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_33.hex_4f.Def_row23_rh_supp_RH66388FastPiece38Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH66388FastPiece38

theorem transition06 : runO cfg oc 498 state38 = state39 := by
  decide +kernel
end RH66388FastPiece38
#print axioms RH66388FastPiece38.transition06


