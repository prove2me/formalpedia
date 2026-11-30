-- Prove2me | Definitions.hex_9d.hex_bd.Def_row23_rh_supp_RH66388FastPiece15Block05
-- name    : row23_rh_supp_RH66388FastPiece15Block05
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-13T22:30:18.096199+00:00
-- url     : https://prove2.me/theorems/9dbdab23-ea2a-4401-bfd9-6151d13e6462
-- title:
--   Row 23 RH support: RH66388FastPiece15Block05
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_93.hex_17.Def_row23_rh_supp_RH66388FastPiece15Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH66388FastPiece15

theorem transition05 : runO cfg oc 3000 state32 = state38 := by
  decide +kernel
end RH66388FastPiece15
#print axioms RH66388FastPiece15.transition05


