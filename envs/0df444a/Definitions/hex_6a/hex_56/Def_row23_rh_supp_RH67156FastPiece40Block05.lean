-- Prove2me | Definitions.hex_6a.hex_56.Def_row23_rh_supp_RH67156FastPiece40Block05
-- name    : row23_rh_supp_RH67156FastPiece40Block05
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T20:50:52.150187+00:00
-- url     : https://prove2.me/theorems/6a561886-8500-451f-b497-8c3685b13d8e
-- title:
--   Row 23 RH support: RH67156FastPiece40Block05
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_0a.hex_7d.Def_row23_rh_supp_RH67156FastPiece40Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156FastPiece40

theorem transition05 : runO cfg oc 3000 state32 = state38 := by
  decide +kernel
end RH67156FastPiece40
#print axioms RH67156FastPiece40.transition05


