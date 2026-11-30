-- Prove2me | Definitions.hex_51.hex_76.Def_row23_rh_supp_RH67156Slab16Fast13Block03
-- name    : row23_rh_supp_RH67156Slab16Fast13Block03
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T22:23:12.082101+00:00
-- url     : https://prove2.me/theorems/5176aff7-a70b-4de7-b74d-f95e29838862
-- title:
--   Row 23 RH support: RH67156Slab16Fast13Block03
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_bc.hex_82.Def_row23_rh_supp_RH67156Slab16Fast13Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156Slab16Fast13
theorem transition03 : runO cfg oc 2000 state08 = state12 := by
  decide +kernel
end RH67156Slab16Fast13
#print axioms RH67156Slab16Fast13.transition03


