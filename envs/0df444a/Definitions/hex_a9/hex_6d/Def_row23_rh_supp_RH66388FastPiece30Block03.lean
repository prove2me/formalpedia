-- Prove2me | Definitions.hex_a9.hex_6d.Def_row23_rh_supp_RH66388FastPiece30Block03
-- name    : row23_rh_supp_RH66388FastPiece30Block03
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-13T22:36:08.920191+00:00
-- url     : https://prove2.me/theorems/a96d8482-dbad-4f27-98f8-876a1a554b22
-- title:
--   Row 23 RH support: RH66388FastPiece30Block03
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_99.hex_b2.Def_row23_rh_supp_RH66388FastPiece30Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH66388FastPiece30

theorem transition03 : runO cfg oc 4000 state16 = state24 := by
  decide +kernel
end RH66388FastPiece30
#print axioms RH66388FastPiece30.transition03


