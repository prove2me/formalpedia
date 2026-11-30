-- Prove2me | Definitions.hex_f6.hex_5c.Def_row23_rh_supp_RH67156FastPiece25Block04
-- name    : row23_rh_supp_RH67156FastPiece25Block04
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T21:29:11.123506+00:00
-- url     : https://prove2.me/theorems/f65c2b4b-8573-4427-82f1-034b37982642
-- title:
--   Row 23 RH support: RH67156FastPiece25Block04
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_fa.hex_1b.Def_row23_rh_supp_RH67156FastPiece25Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156FastPiece25

theorem transition04 : runO cfg oc 4000 state24 = state32 := by
  decide +kernel
end RH67156FastPiece25
#print axioms RH67156FastPiece25.transition04


