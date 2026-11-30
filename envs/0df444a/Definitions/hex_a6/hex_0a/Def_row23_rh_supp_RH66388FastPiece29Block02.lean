-- Prove2me | Definitions.hex_a6.hex_0a.Def_row23_rh_supp_RH66388FastPiece29Block02
-- name    : row23_rh_supp_RH66388FastPiece29Block02
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-13T22:35:33.573993+00:00
-- url     : https://prove2.me/theorems/a60a7573-77f0-4414-975f-0afb3f2d7929
-- title:
--   Row 23 RH support: RH66388FastPiece29Block02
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

theorem transition02 : runO cfg oc 4000 state08 = state16 := by
  decide +kernel
end RH66388FastPiece29
#print axioms RH66388FastPiece29.transition02


