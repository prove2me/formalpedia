-- Prove2me | Definitions.hex_9c.hex_59.Def_row23_rh_supp_RH67156Slab16Fast02Block08
-- name    : row23_rh_supp_RH67156Slab16Fast02Block08
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T21:57:37.236115+00:00
-- url     : https://prove2.me/theorems/9c5922ea-7e22-4d5b-9a56-e0fc898f7ac3
-- title:
--   Row 23 RH support: RH67156Slab16Fast02Block08
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_ea.hex_3c.Def_row23_rh_supp_RH67156Slab16Fast02Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156Slab16Fast02
theorem transition08 : runO cfg oc 2000 state28 = state32 := by
  decide +kernel
end RH67156Slab16Fast02
#print axioms RH67156Slab16Fast02.transition08


