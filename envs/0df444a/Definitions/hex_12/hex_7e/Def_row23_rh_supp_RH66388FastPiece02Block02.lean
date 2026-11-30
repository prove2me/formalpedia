-- Prove2me | Definitions.hex_12.hex_7e.Def_row23_rh_supp_RH66388FastPiece02Block02
-- name    : row23_rh_supp_RH66388FastPiece02Block02
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-13T22:22:27.790453+00:00
-- url     : https://prove2.me/theorems/127e2a1e-aa66-4d38-95d6-cc2b3ffa45a7
-- title:
--   Row 23 RH support: RH66388FastPiece02Block02
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_6f.hex_4e.Def_row23_rh_supp_RH66388FastPiece02Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH66388FastPiece02

theorem transition02 : runO cfg oc 4000 state08 = state16 := by
  decide +kernel
end RH66388FastPiece02
#print axioms RH66388FastPiece02.transition02


