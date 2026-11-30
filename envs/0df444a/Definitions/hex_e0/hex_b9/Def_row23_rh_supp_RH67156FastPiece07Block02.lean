-- Prove2me | Definitions.hex_e0.hex_b9.Def_row23_rh_supp_RH67156FastPiece07Block02
-- name    : row23_rh_supp_RH67156FastPiece07Block02
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T21:07:25.855895+00:00
-- url     : https://prove2.me/theorems/e0b9da58-d88a-4f5d-a27e-55134f257775
-- title:
--   Row 23 RH support: RH67156FastPiece07Block02
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_c5.hex_96.Def_row23_rh_supp_RH67156FastPiece07Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156FastPiece07

theorem transition02 : runO cfg oc 4000 state08 = state16 := by
  decide +kernel
end RH67156FastPiece07
#print axioms RH67156FastPiece07.transition02


