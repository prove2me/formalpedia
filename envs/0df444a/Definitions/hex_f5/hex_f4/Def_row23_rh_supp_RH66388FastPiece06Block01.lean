-- Prove2me | Definitions.hex_f5.hex_f4.Def_row23_rh_supp_RH66388FastPiece06Block01
-- name    : row23_rh_supp_RH66388FastPiece06Block01
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-13T22:24:08.879198+00:00
-- url     : https://prove2.me/theorems/f5f4569a-66cc-4ec0-88ff-c6ef4dd34c82
-- title:
--   Row 23 RH support: RH66388FastPiece06Block01
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_fd.hex_36.Def_row23_rh_supp_RH66388FastPiece06Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH66388FastPiece06

theorem transition01 : runO cfg oc 4000 state00 = state08 := by
  decide +kernel
end RH66388FastPiece06
#print axioms RH66388FastPiece06.transition01


