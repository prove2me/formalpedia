-- Prove2me | Definitions.hex_a9.hex_71.Def_row23_rh_supp_RH67156FastPiece10Block05
-- name    : row23_rh_supp_RH67156FastPiece10Block05
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T21:12:39.818393+00:00
-- url     : https://prove2.me/theorems/a9710cfa-4047-494f-874b-70c0c7a432c0
-- title:
--   Row 23 RH support: RH67156FastPiece10Block05
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_6d.hex_33.Def_row23_rh_supp_RH67156FastPiece10Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156FastPiece10

theorem transition05 : runO cfg oc 3000 state32 = state38 := by
  decide +kernel
end RH67156FastPiece10
#print axioms RH67156FastPiece10.transition05


