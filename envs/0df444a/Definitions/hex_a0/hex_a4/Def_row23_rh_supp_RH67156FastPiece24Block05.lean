-- Prove2me | Definitions.hex_a0.hex_a4.Def_row23_rh_supp_RH67156FastPiece24Block05
-- name    : row23_rh_supp_RH67156FastPiece24Block05
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T21:28:01.513173+00:00
-- url     : https://prove2.me/theorems/a0a4c6e6-f56a-4f01-961e-aa8dba544503
-- title:
--   Row 23 RH support: RH67156FastPiece24Block05
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_79.hex_3d.Def_row23_rh_supp_RH67156FastPiece24Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156FastPiece24

theorem transition05 : runO cfg oc 3000 state32 = state38 := by
  decide +kernel
end RH67156FastPiece24
#print axioms RH67156FastPiece24.transition05


