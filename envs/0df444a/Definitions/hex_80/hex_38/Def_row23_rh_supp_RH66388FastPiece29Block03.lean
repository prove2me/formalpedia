-- Prove2me | Definitions.hex_80.hex_38.Def_row23_rh_supp_RH66388FastPiece29Block03
-- name    : row23_rh_supp_RH66388FastPiece29Block03
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-13T22:35:45.513583+00:00
-- url     : https://prove2.me/theorems/8038e34a-f407-4179-b83a-0bd3d80f0e88
-- title:
--   Row 23 RH support: RH66388FastPiece29Block03
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_5e.hex_8e.Def_row23_rh_supp_RH66388FastPiece29Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH66388FastPiece29

theorem transition03 : runO cfg oc 4000 state16 = state24 := by
  decide +kernel
end RH66388FastPiece29
#print axioms RH66388FastPiece29.transition03


