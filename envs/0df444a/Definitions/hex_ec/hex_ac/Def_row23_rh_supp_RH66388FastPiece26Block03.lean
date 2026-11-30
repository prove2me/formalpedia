-- Prove2me | Definitions.hex_ec.hex_ac.Def_row23_rh_supp_RH66388FastPiece26Block03
-- name    : row23_rh_supp_RH66388FastPiece26Block03
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-13T22:34:41.500469+00:00
-- url     : https://prove2.me/theorems/ecac3e59-07e7-4b03-96da-54edcd03f73a
-- title:
--   Row 23 RH support: RH66388FastPiece26Block03
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_5a.hex_c3.Def_row23_rh_supp_RH66388FastPiece26Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH66388FastPiece26

theorem transition03 : runO cfg oc 4000 state16 = state24 := by
  decide +kernel
end RH66388FastPiece26
#print axioms RH66388FastPiece26.transition03


