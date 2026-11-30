-- Prove2me | Definitions.hex_cb.hex_16.Def_row23_rh_supp_RH67156FastPiece38Block06
-- name    : row23_rh_supp_RH67156FastPiece38Block06
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T21:47:52.271082+00:00
-- url     : https://prove2.me/theorems/cb1635ff-62ee-4323-afac-0ff8ba0017d9
-- title:
--   Row 23 RH support: RH67156FastPiece38Block06
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_ae.hex_6c.Def_row23_rh_supp_RH67156FastPiece38Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156FastPiece38

theorem transition06 : runO cfg oc 498 state38 = state39 := by
  decide +kernel
end RH67156FastPiece38
#print axioms RH67156FastPiece38.transition06


