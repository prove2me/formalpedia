-- Prove2me | Definitions.hex_a0.hex_8a.Def_row23_rh_supp_RH66388Slab16Fast09Block07
-- name    : row23_rh_supp_RH66388Slab16Fast09Block07
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-13T22:45:54.078025+00:00
-- url     : https://prove2.me/theorems/a08aef2b-9b9e-4e7b-96b6-690b7b9c6094
-- title:
--   Row 23 RH support: RH66388Slab16Fast09Block07
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_0b.hex_f7.Def_row23_rh_supp_RH66388Slab16Fast09Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH66388Slab16Fast09
theorem transition07 : runO cfg oc 2000 state24 = state28 := by
  decide +kernel
end RH66388Slab16Fast09
#print axioms RH66388Slab16Fast09.transition07


