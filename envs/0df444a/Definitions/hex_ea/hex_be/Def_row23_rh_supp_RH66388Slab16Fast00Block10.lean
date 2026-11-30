-- Prove2me | Definitions.hex_ea.hex_be.Def_row23_rh_supp_RH66388Slab16Fast00Block10
-- name    : row23_rh_supp_RH66388Slab16Fast00Block10
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-13T22:39:50.313723+00:00
-- url     : https://prove2.me/theorems/eabe82de-1ee2-449e-8853-fe40a4b5a01b
-- title:
--   Row 23 RH support: RH66388Slab16Fast00Block10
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
theorem transition10 : runO cfg oc 1000 state36 = state38 := by
  decide +kernel
end RH66388Slab16Fast00
#print axioms RH66388Slab16Fast00.transition10


