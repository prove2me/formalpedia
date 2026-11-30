-- Prove2me | Definitions.hex_d6.hex_da.Def_row23_rh_supp_RH66388FastPiece21Block05
-- name    : row23_rh_supp_RH66388FastPiece21Block05
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-13T22:32:41.475904+00:00
-- url     : https://prove2.me/theorems/d6da1148-b1b6-47fd-a308-15bcd79f952f
-- title:
--   Row 23 RH support: RH66388FastPiece21Block05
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

theorem transition05 : runO cfg oc 3000 state32 = state38 := by
  decide +kernel
end RH66388FastPiece21
#print axioms RH66388FastPiece21.transition05


