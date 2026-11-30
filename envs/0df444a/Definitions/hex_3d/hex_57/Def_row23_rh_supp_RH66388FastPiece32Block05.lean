-- Prove2me | Definitions.hex_3d.hex_57.Def_row23_rh_supp_RH66388FastPiece32Block05
-- name    : row23_rh_supp_RH66388FastPiece32Block05
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-13T22:36:37.7218+00:00
-- url     : https://prove2.me/theorems/3d5716df-9d8e-46e4-935c-637bfc0d9d4b
-- title:
--   Row 23 RH support: RH66388FastPiece32Block05
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_41.hex_2b.Def_row23_rh_supp_RH66388FastPiece32Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH66388FastPiece32

theorem transition05 : runO cfg oc 3000 state32 = state38 := by
  decide +kernel
end RH66388FastPiece32
#print axioms RH66388FastPiece32.transition05


