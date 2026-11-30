-- Prove2me | Definitions.hex_28.hex_e2.Def_row23_rh_supp_RH66388Slab16Fast15Block11
-- name    : row23_rh_supp_RH66388Slab16Fast15Block11
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-13T22:50:42.044734+00:00
-- url     : https://prove2.me/theorems/28e28d86-6ff0-4cc2-bdc2-dbae40f27f78
-- title:
--   Row 23 RH support: RH66388Slab16Fast15Block11
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_05.hex_37.Def_row23_rh_supp_RH66388Slab16Fast15Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH66388Slab16Fast15
theorem transition11 : runO cfg oc 499 state38 = state39 := by
  decide +kernel
end RH66388Slab16Fast15
#print axioms RH66388Slab16Fast15.transition11


