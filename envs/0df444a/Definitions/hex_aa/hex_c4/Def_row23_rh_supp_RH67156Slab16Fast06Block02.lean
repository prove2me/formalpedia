-- Prove2me | Definitions.hex_aa.hex_c4.Def_row23_rh_supp_RH67156Slab16Fast06Block02
-- name    : row23_rh_supp_RH67156Slab16Fast06Block02
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T22:09:14.406981+00:00
-- url     : https://prove2.me/theorems/aac4be65-514c-4d5a-b783-c1d7b3db6bbb
-- title:
--   Row 23 RH support: RH67156Slab16Fast06Block02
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
theorem transition02 : runO cfg oc 2000 state04 = state08 := by
  decide +kernel
end RH67156Slab16Fast06
#print axioms RH67156Slab16Fast06.transition02


