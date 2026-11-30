-- Prove2me | Definitions.hex_bc.hex_6a.Def_row23_rh_supp_RH67156Slab16Fast11Block07
-- name    : row23_rh_supp_RH67156Slab16Fast11Block07
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T22:18:29.244076+00:00
-- url     : https://prove2.me/theorems/bc6a8672-072d-4ded-8cd2-b4a48c0a7f10
-- title:
--   Row 23 RH support: RH67156Slab16Fast11Block07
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
theorem transition07 : runO cfg oc 2000 state24 = state28 := by
  decide +kernel
end RH67156Slab16Fast11
#print axioms RH67156Slab16Fast11.transition07


