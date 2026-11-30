-- Prove2me | Definitions.hex_5c.hex_5c.Def_row23_rh_supp_RH67156FastPiece31Block04
-- name    : row23_rh_supp_RH67156FastPiece31Block04
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T21:37:54.104584+00:00
-- url     : https://prove2.me/theorems/5c5c7068-4450-4494-8a00-a4415ad0d39d
-- title:
--   Row 23 RH support: RH67156FastPiece31Block04
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_5b.hex_55.Def_row23_rh_supp_RH67156FastPiece31Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156FastPiece31

theorem transition04 : runO cfg oc 4000 state24 = state32 := by
  decide +kernel
end RH67156FastPiece31
#print axioms RH67156FastPiece31.transition04


