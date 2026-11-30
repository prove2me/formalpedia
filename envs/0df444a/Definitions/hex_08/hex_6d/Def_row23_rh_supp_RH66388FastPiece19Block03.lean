-- Prove2me | Definitions.hex_08.hex_6d.Def_row23_rh_supp_RH66388FastPiece19Block03
-- name    : row23_rh_supp_RH66388FastPiece19Block03
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-13T22:32:00.203379+00:00
-- url     : https://prove2.me/theorems/086d8a92-58df-4f5d-a3ed-0ff98b981fdf
-- title:
--   Row 23 RH support: RH66388FastPiece19Block03
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_da.hex_b9.Def_row23_rh_supp_RH66388FastPiece19Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH66388FastPiece19

theorem transition03 : runO cfg oc 4000 state16 = state24 := by
  decide +kernel
end RH66388FastPiece19
#print axioms RH66388FastPiece19.transition03


