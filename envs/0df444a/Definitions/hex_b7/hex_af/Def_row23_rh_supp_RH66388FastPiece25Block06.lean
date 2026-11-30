-- Prove2me | Definitions.hex_b7.hex_af.Def_row23_rh_supp_RH66388FastPiece25Block06
-- name    : row23_rh_supp_RH66388FastPiece25Block06
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-13T22:34:00.568198+00:00
-- url     : https://prove2.me/theorems/b7af8889-5be8-4da0-aaa5-3353217a65ed
-- title:
--   Row 23 RH support: RH66388FastPiece25Block06
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_ec.hex_5e.Def_row23_rh_supp_RH66388FastPiece25Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH66388FastPiece25

theorem transition06 : runO cfg oc 498 state38 = state39 := by
  decide +kernel
end RH66388FastPiece25
#print axioms RH66388FastPiece25.transition06


