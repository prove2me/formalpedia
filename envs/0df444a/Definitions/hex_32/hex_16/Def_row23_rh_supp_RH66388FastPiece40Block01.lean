-- Prove2me | Definitions.hex_32.hex_16.Def_row23_rh_supp_RH66388FastPiece40Block01
-- name    : row23_rh_supp_RH66388FastPiece40Block01
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-13T22:21:17.6432+00:00
-- url     : https://prove2.me/theorems/32169344-e6fe-4643-96d4-d7a692480431
-- title:
--   Row 23 RH support: RH66388FastPiece40Block01
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_bd.hex_e8.Def_row23_rh_supp_RH66388FastPiece40Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH66388FastPiece40

theorem transition01 : runO cfg oc 4000 state00 = state08 := by
  decide +kernel
end RH66388FastPiece40
#print axioms RH66388FastPiece40.transition01


