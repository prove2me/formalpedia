-- Prove2me | Definitions.hex_c0.hex_9f.Def_row23_rh_supp_RH67156Slab16Fast06Block09
-- name    : row23_rh_supp_RH67156Slab16Fast06Block09
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T22:09:48.032821+00:00
-- url     : https://prove2.me/theorems/c09f2a79-a1e4-43c8-8971-871b6df54e90
-- title:
--   Row 23 RH support: RH67156Slab16Fast06Block09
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
theorem transition09 : runO cfg oc 2000 state32 = state36 := by
  decide +kernel
end RH67156Slab16Fast06
#print axioms RH67156Slab16Fast06.transition09


