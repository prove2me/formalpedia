-- Prove2me | Definitions.hex_9c.hex_27.Def_row23_rh_supp_RH66388FastPiece24Block01
-- name    : row23_rh_supp_RH66388FastPiece24Block01
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-13T22:33:35.411008+00:00
-- url     : https://prove2.me/theorems/9c277282-9abf-42e1-ae94-56d314608d42
-- title:
--   Row 23 RH support: RH66388FastPiece24Block01
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_09.hex_fa.Def_row23_rh_supp_RH66388FastPiece24Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH66388FastPiece24

theorem transition01 : runO cfg oc 4000 state00 = state08 := by
  decide +kernel
end RH66388FastPiece24
#print axioms RH66388FastPiece24.transition01


