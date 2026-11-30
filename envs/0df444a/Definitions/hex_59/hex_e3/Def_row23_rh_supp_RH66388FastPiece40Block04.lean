-- Prove2me | Definitions.hex_59.hex_e3.Def_row23_rh_supp_RH66388FastPiece40Block04
-- name    : row23_rh_supp_RH66388FastPiece40Block04
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-13T22:21:31.722205+00:00
-- url     : https://prove2.me/theorems/59e3ac47-fcaf-472e-9fa2-1d268b1d7951
-- title:
--   Row 23 RH support: RH66388FastPiece40Block04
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

theorem transition04 : runO cfg oc 4000 state24 = state32 := by
  decide +kernel
end RH66388FastPiece40
#print axioms RH66388FastPiece40.transition04


