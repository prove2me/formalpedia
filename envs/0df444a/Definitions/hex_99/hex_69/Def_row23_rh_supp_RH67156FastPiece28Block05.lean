-- Prove2me | Definitions.hex_99.hex_69.Def_row23_rh_supp_RH67156FastPiece28Block05
-- name    : row23_rh_supp_RH67156FastPiece28Block05
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T21:33:19.550448+00:00
-- url     : https://prove2.me/theorems/9969c966-e6e9-4f73-8b32-e459db990f1c
-- title:
--   Row 23 RH support: RH67156FastPiece28Block05
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_02.hex_07.Def_row23_rh_supp_RH67156FastPiece28Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156FastPiece28

theorem transition05 : runO cfg oc 3000 state32 = state38 := by
  decide +kernel
end RH67156FastPiece28
#print axioms RH67156FastPiece28.transition05


