-- Prove2me | Definitions.hex_98.hex_80.Def_row23_rh_supp_RH66388FastPiece21Block02
-- name    : row23_rh_supp_RH66388FastPiece21Block02
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-13T22:32:35.272199+00:00
-- url     : https://prove2.me/theorems/9880f7c0-de50-4ee7-9225-ce4d70eb80bf
-- title:
--   Row 23 RH support: RH66388FastPiece21Block02
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_e3.hex_0f.Def_row23_rh_supp_RH66388FastPiece21Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH66388FastPiece21

theorem transition02 : runO cfg oc 4000 state08 = state16 := by
  decide +kernel
end RH66388FastPiece21
#print axioms RH66388FastPiece21.transition02


