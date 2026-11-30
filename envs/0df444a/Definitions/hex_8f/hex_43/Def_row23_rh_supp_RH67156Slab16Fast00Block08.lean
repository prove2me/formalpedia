-- Prove2me | Definitions.hex_8f.hex_43.Def_row23_rh_supp_RH67156Slab16Fast00Block08
-- name    : row23_rh_supp_RH67156Slab16Fast00Block08
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T21:51:15.275003+00:00
-- url     : https://prove2.me/theorems/8f4352f8-b215-4bff-8436-2254d1aaeea4
-- title:
--   Row 23 RH support: RH67156Slab16Fast00Block08
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_70.hex_73.Def_row23_rh_supp_RH67156Slab16Fast00Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156Slab16Fast00
theorem transition08 : runO cfg oc 2000 state28 = state32 := by
  decide +kernel
end RH67156Slab16Fast00
#print axioms RH67156Slab16Fast00.transition08


