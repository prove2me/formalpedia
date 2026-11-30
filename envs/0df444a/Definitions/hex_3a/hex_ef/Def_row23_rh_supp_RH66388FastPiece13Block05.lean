-- Prove2me | Definitions.hex_3a.hex_ef.Def_row23_rh_supp_RH66388FastPiece13Block05
-- name    : row23_rh_supp_RH66388FastPiece13Block05
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-13T22:28:19.472082+00:00
-- url     : https://prove2.me/theorems/3aef0001-6760-4f54-ad00-70332b9b42af
-- title:
--   Row 23 RH support: RH66388FastPiece13Block05
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_1e.hex_9b.Def_row23_rh_supp_RH66388FastPiece13Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH66388FastPiece13

theorem transition05 : runO cfg oc 3000 state32 = state38 := by
  decide +kernel
end RH66388FastPiece13
#print axioms RH66388FastPiece13.transition05


