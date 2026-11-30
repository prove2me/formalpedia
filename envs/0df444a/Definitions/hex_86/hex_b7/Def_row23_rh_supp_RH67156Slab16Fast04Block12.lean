-- Prove2me | Definitions.hex_86.hex_b7.Def_row23_rh_supp_RH67156Slab16Fast04Block12
-- name    : row23_rh_supp_RH67156Slab16Fast04Block12
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T22:06:47.819775+00:00
-- url     : https://prove2.me/theorems/86b746b3-b8eb-4f90-a6e1-4368d4f6ce8e
-- title:
--   Row 23 RH support: RH67156Slab16Fast04Block12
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
theorem transition12 : runO cfg oc 1 state39 = state40 := by
  decide +kernel
end RH67156Slab16Fast04
#print axioms RH67156Slab16Fast04.transition12


