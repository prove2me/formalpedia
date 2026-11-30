-- Prove2me | Definitions.hex_c2.hex_12.Def_row23_rh_supp_RH66388FastPiece05Block02
-- name    : row23_rh_supp_RH66388FastPiece05Block02
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-13T22:23:35.516126+00:00
-- url     : https://prove2.me/theorems/c212fd4f-9e47-4abd-bdf9-4157ef25a977
-- title:
--   Row 23 RH support: RH66388FastPiece05Block02
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_ba.hex_16.Def_row23_rh_supp_RH66388FastPiece05Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH66388FastPiece05

theorem transition02 : runO cfg oc 4000 state08 = state16 := by
  decide +kernel
end RH66388FastPiece05
#print axioms RH66388FastPiece05.transition02


