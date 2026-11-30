-- Prove2me | Definitions.hex_2c.hex_09.Def_row23_rh_supp_RH67156Slab16Fast04Block07
-- name    : row23_rh_supp_RH67156Slab16Fast04Block07
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T22:06:25.730813+00:00
-- url     : https://prove2.me/theorems/2c09b6fe-89d6-4bf2-abcd-a9215990921d
-- title:
--   Row 23 RH support: RH67156Slab16Fast04Block07
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_20.hex_22.Def_row23_rh_supp_RH67156Slab16Fast04Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156Slab16Fast04
theorem transition07 : runO cfg oc 2000 state24 = state28 := by
  decide +kernel
end RH67156Slab16Fast04
#print axioms RH67156Slab16Fast04.transition07


