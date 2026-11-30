-- Prove2me | Definitions.hex_b9.hex_6e.Def_row23_rh_supp_RH66388FastPiece39Block05
-- name    : row23_rh_supp_RH66388FastPiece39Block05
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-13T22:39:24.017032+00:00
-- url     : https://prove2.me/theorems/b96ec3d7-95fb-4c04-a046-ad7bd9df800b
-- title:
--   Row 23 RH support: RH66388FastPiece39Block05
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_35.hex_36.Def_row23_rh_supp_RH66388FastPiece39Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH66388FastPiece39

theorem transition05 : runO cfg oc 3000 state32 = state38 := by
  decide +kernel
end RH66388FastPiece39
#print axioms RH66388FastPiece39.transition05


