-- Prove2me | Definitions.hex_00.hex_3d.Def_row23_rh_supp_RH67156FastPiece21Block05
-- name    : row23_rh_supp_RH67156FastPiece21Block05
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T21:24:31.742604+00:00
-- url     : https://prove2.me/theorems/003d3a77-61b0-4e25-973c-d5046b23158d
-- title:
--   Row 23 RH support: RH67156FastPiece21Block05
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_7d.hex_98.Def_row23_rh_supp_RH67156FastPiece21Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156FastPiece21

theorem transition05 : runO cfg oc 3000 state32 = state38 := by
  decide +kernel
end RH67156FastPiece21
#print axioms RH67156FastPiece21.transition05


