-- Prove2me | Definitions.hex_3c.hex_d6.Def_row23_rh_supp_RH66388Slab16Fast00Block11
-- name    : row23_rh_supp_RH66388Slab16Fast00Block11
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-13T22:39:57.993515+00:00
-- url     : https://prove2.me/theorems/3cd66a1c-1927-4865-9465-c7021fcdb654
-- title:
--   Row 23 RH support: RH66388Slab16Fast00Block11
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_5a.hex_86.Def_row23_rh_supp_RH66388Slab16Fast00Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH66388Slab16Fast00
theorem transition11 : runO cfg oc 499 state38 = state39 := by
  decide +kernel
end RH66388Slab16Fast00
#print axioms RH66388Slab16Fast00.transition11


