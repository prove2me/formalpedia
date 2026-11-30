-- Prove2me | Definitions.hex_f5.hex_96.Def_row23_rh_supp_RH66388FastPiece34Block06
-- name    : row23_rh_supp_RH66388FastPiece34Block06
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-13T22:37:24.771348+00:00
-- url     : https://prove2.me/theorems/f596b4ed-d902-439e-9445-33a7d29bc13a
-- title:
--   Row 23 RH support: RH66388FastPiece34Block06
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_85.hex_2b.Def_row23_rh_supp_RH66388FastPiece34Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH66388FastPiece34

theorem transition06 : runO cfg oc 498 state38 = state39 := by
  decide +kernel
end RH66388FastPiece34
#print axioms RH66388FastPiece34.transition06


