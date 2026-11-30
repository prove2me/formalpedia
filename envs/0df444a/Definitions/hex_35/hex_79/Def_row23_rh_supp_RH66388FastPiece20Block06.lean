-- Prove2me | Definitions.hex_35.hex_79.Def_row23_rh_supp_RH66388FastPiece20Block06
-- name    : row23_rh_supp_RH66388FastPiece20Block06
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-13T22:32:16.580305+00:00
-- url     : https://prove2.me/theorems/3579e638-d4f4-4e26-ae22-3e62d9b63fbb
-- title:
--   Row 23 RH support: RH66388FastPiece20Block06
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_2e.hex_d6.Def_row23_rh_supp_RH66388FastPiece20Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH66388FastPiece20

theorem transition06 : runO cfg oc 498 state38 = state39 := by
  decide +kernel
end RH66388FastPiece20
#print axioms RH66388FastPiece20.transition06


