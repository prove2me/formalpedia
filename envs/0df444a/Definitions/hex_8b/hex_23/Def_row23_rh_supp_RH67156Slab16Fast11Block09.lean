-- Prove2me | Definitions.hex_8b.hex_23.Def_row23_rh_supp_RH67156Slab16Fast11Block09
-- name    : row23_rh_supp_RH67156Slab16Fast11Block09
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T22:18:44.191916+00:00
-- url     : https://prove2.me/theorems/8b23d18c-b5de-4033-9251-a9c48847ff14
-- title:
--   Row 23 RH support: RH67156Slab16Fast11Block09
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_f1.hex_91.Def_row23_rh_supp_RH67156Slab16Fast11Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156Slab16Fast11
theorem transition09 : runO cfg oc 2000 state32 = state36 := by
  decide +kernel
end RH67156Slab16Fast11
#print axioms RH67156Slab16Fast11.transition09


