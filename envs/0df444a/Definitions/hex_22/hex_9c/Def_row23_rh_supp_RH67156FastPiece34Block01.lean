-- Prove2me | Definitions.hex_22.hex_9c.Def_row23_rh_supp_RH67156FastPiece34Block01
-- name    : row23_rh_supp_RH67156FastPiece34Block01
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T21:41:22.886471+00:00
-- url     : https://prove2.me/theorems/229c033d-271c-46d7-a243-1498d7e8ad99
-- title:
--   Row 23 RH support: RH67156FastPiece34Block01
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_07.hex_9a.Def_row23_rh_supp_RH67156FastPiece34Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156FastPiece34

theorem transition01 : runO cfg oc 4000 state00 = state08 := by
  decide +kernel
end RH67156FastPiece34
#print axioms RH67156FastPiece34.transition01


