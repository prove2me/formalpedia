-- Prove2me | Definitions.hex_73.hex_e6.Def_row23_rh_supp_RH67156FastPiece26Block02
-- name    : row23_rh_supp_RH67156FastPiece26Block02
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T21:30:13.686279+00:00
-- url     : https://prove2.me/theorems/73e68da4-1789-42d7-93c4-31e204cb889e
-- title:
--   Row 23 RH support: RH67156FastPiece26Block02
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_d4.hex_10.Def_row23_rh_supp_RH67156FastPiece26Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156FastPiece26

theorem transition02 : runO cfg oc 4000 state08 = state16 := by
  decide +kernel
end RH67156FastPiece26
#print axioms RH67156FastPiece26.transition02


