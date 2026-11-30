-- Prove2me | Definitions.hex_42.hex_44.Def_row23_rh_supp_RH66388FastPiece16Block04
-- name    : row23_rh_supp_RH66388FastPiece16Block04
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-13T22:30:23.844395+00:00
-- url     : https://prove2.me/theorems/42443bcb-ba9d-4a38-9b9e-b609d7f0b8c7
-- title:
--   Row 23 RH support: RH66388FastPiece16Block04
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_a7.hex_58.Def_row23_rh_supp_RH66388FastPiece16Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH66388FastPiece16

theorem transition04 : runO cfg oc 4000 state24 = state32 := by
  decide +kernel
end RH66388FastPiece16
#print axioms RH66388FastPiece16.transition04


