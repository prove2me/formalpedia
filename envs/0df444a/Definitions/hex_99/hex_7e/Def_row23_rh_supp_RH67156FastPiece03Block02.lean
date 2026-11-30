-- Prove2me | Definitions.hex_99.hex_7e.Def_row23_rh_supp_RH67156FastPiece03Block02
-- name    : row23_rh_supp_RH67156FastPiece03Block02
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T20:59:39.581505+00:00
-- url     : https://prove2.me/theorems/997ea452-ba97-4f28-bc43-d14b7e5bb749
-- title:
--   Row 23 RH support: RH67156FastPiece03Block02
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_b7.hex_aa.Def_row23_rh_supp_RH67156FastPiece03Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156FastPiece03

theorem transition02 : runO cfg oc 4000 state08 = state16 := by
  decide +kernel
end RH67156FastPiece03
#print axioms RH67156FastPiece03.transition02


