-- Prove2me | Definitions.hex_45.hex_88.Def_row23_rh_supp_RH66388Slab16Fast06Block11
-- name    : row23_rh_supp_RH66388Slab16Fast06Block11
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-13T22:43:45.266197+00:00
-- url     : https://prove2.me/theorems/4588ae9a-f680-4851-ac8b-a59c9a0b2b4a
-- title:
--   Row 23 RH support: RH66388Slab16Fast06Block11
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_92.hex_ae.Def_row23_rh_supp_RH66388Slab16Fast06Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH66388Slab16Fast06
theorem transition11 : runO cfg oc 499 state38 = state39 := by
  decide +kernel
end RH66388Slab16Fast06
#print axioms RH66388Slab16Fast06.transition11


