-- Prove2me | Definitions.hex_30.hex_08.Def_row23_rh_supp_RH67156Slab16Fast06Block06
-- name    : row23_rh_supp_RH67156Slab16Fast06Block06
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T22:09:34.636938+00:00
-- url     : https://prove2.me/theorems/3008110f-b6b1-4b84-acab-41a499a71f96
-- title:
--   Row 23 RH support: RH67156Slab16Fast06Block06
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_44.hex_bd.Def_row23_rh_supp_RH67156Slab16Fast06Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156Slab16Fast06
theorem transition06 : runO cfg oc 2000 state20 = state24 := by
  decide +kernel
end RH67156Slab16Fast06
#print axioms RH67156Slab16Fast06.transition06


