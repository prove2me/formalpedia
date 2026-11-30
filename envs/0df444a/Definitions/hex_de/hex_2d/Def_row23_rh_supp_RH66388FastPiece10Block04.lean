-- Prove2me | Definitions.hex_de.hex_2d.Def_row23_rh_supp_RH66388FastPiece10Block04
-- name    : row23_rh_supp_RH66388FastPiece10Block04
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-13T22:26:38.972211+00:00
-- url     : https://prove2.me/theorems/de2dfb3e-795a-4190-9b97-aa820dfad63b
-- title:
--   Row 23 RH support: RH66388FastPiece10Block04
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_df.hex_89.Def_row23_rh_supp_RH66388FastPiece10Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH66388FastPiece10

theorem transition04 : runO cfg oc 4000 state24 = state32 := by
  decide +kernel
end RH66388FastPiece10
#print axioms RH66388FastPiece10.transition04


