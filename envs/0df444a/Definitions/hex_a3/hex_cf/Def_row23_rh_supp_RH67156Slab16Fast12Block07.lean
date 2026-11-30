-- Prove2me | Definitions.hex_a3.hex_cf.Def_row23_rh_supp_RH67156Slab16Fast12Block07
-- name    : row23_rh_supp_RH67156Slab16Fast12Block07
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T22:19:57.156051+00:00
-- url     : https://prove2.me/theorems/a3cf873b-f0d6-45bc-84e4-30f86f86c346
-- title:
--   Row 23 RH support: RH67156Slab16Fast12Block07
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_44.hex_b8.Def_row23_rh_supp_RH67156Slab16Fast12Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156Slab16Fast12
theorem transition07 : runO cfg oc 2000 state24 = state28 := by
  decide +kernel
end RH67156Slab16Fast12
#print axioms RH67156Slab16Fast12.transition07


