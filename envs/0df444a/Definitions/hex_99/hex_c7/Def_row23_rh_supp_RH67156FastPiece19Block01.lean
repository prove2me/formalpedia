-- Prove2me | Definitions.hex_99.hex_c7.Def_row23_rh_supp_RH67156FastPiece19Block01
-- name    : row23_rh_supp_RH67156FastPiece19Block01
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T21:22:10.372036+00:00
-- url     : https://prove2.me/theorems/99c78ecc-dec8-40dc-8a49-ebf058c4c4d3
-- title:
--   Row 23 RH support: RH67156FastPiece19Block01
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_65.hex_c0.Def_row23_rh_supp_RH67156FastPiece19Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156FastPiece19

theorem transition01 : runO cfg oc 4000 state00 = state08 := by
  decide +kernel
end RH67156FastPiece19
#print axioms RH67156FastPiece19.transition01


