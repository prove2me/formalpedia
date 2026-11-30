-- Prove2me | Definitions.hex_ba.hex_c7.Def_row23_rh_supp_RH67156FastPiece37Block06
-- name    : row23_rh_supp_RH67156FastPiece37Block06
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T21:46:40.646029+00:00
-- url     : https://prove2.me/theorems/bac75926-1e25-4fd6-a107-2fd9cde92f68
-- title:
--   Row 23 RH support: RH67156FastPiece37Block06
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_d9.hex_99.Def_row23_rh_supp_RH67156FastPiece37Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156FastPiece37

theorem transition06 : runO cfg oc 498 state38 = state39 := by
  decide +kernel
end RH67156FastPiece37
#print axioms RH67156FastPiece37.transition06


