-- Prove2me | Definitions.hex_89.hex_de.Def_row23_rh_supp_RH66388FastPiece21Block03
-- name    : row23_rh_supp_RH66388FastPiece21Block03
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-13T22:32:37.356825+00:00
-- url     : https://prove2.me/theorems/89de2886-8825-4ba1-a323-543213a6084d
-- title:
--   Row 23 RH support: RH66388FastPiece21Block03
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

theorem transition03 : runO cfg oc 4000 state16 = state24 := by
  decide +kernel
end RH66388FastPiece21
#print axioms RH66388FastPiece21.transition03


