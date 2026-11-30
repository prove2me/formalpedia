-- Prove2me | Definitions.hex_05.hex_76.Def_row23_rh_supp_RH67156Slab16Fast08Block08
-- name    : row23_rh_supp_RH67156Slab16Fast08Block08
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T22:12:44.244352+00:00
-- url     : https://prove2.me/theorems/05760d8c-fbdf-46a9-857d-5a20070183cf
-- title:
--   Row 23 RH support: RH67156Slab16Fast08Block08
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_62.hex_8b.Def_row23_rh_supp_RH67156Slab16Fast08Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156Slab16Fast08
theorem transition08 : runO cfg oc 2000 state28 = state32 := by
  decide +kernel
end RH67156Slab16Fast08
#print axioms RH67156Slab16Fast08.transition08


