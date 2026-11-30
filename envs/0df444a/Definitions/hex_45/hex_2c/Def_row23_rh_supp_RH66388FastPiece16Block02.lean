-- Prove2me | Definitions.hex_45.hex_2c.Def_row23_rh_supp_RH66388FastPiece16Block02
-- name    : row23_rh_supp_RH66388FastPiece16Block02
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-13T22:30:34.723339+00:00
-- url     : https://prove2.me/theorems/452c7f4f-f2e6-4aeb-84b5-820ae98fc769
-- title:
--   Row 23 RH support: RH66388FastPiece16Block02
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_a7.hex_58.Def_row23_rh_supp_RH66388FastPiece16Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH66388FastPiece16

theorem transition02 : runO cfg oc 4000 state08 = state16 := by
  decide +kernel
end RH66388FastPiece16
#print axioms RH66388FastPiece16.transition02


