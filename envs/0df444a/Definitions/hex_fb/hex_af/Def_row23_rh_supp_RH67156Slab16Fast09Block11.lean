-- Prove2me | Definitions.hex_fb.hex_af.Def_row23_rh_supp_RH67156Slab16Fast09Block11
-- name    : row23_rh_supp_RH67156Slab16Fast09Block11
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T22:14:33.969969+00:00
-- url     : https://prove2.me/theorems/fbaffcf1-12eb-4d06-97b5-5ed4b8e1403c
-- title:
--   Row 23 RH support: RH67156Slab16Fast09Block11
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_8e.hex_3c.Def_row23_rh_supp_RH67156Slab16Fast09Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156Slab16Fast09
theorem transition11 : runO cfg oc 499 state38 = state39 := by
  decide +kernel
end RH67156Slab16Fast09
#print axioms RH67156Slab16Fast09.transition11


