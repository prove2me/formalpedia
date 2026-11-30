-- Prove2me | Definitions.hex_65.hex_47.Def_row23_rh_supp_RH67156Slab16Fast09Block02
-- name    : row23_rh_supp_RH67156Slab16Fast09Block02
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T22:13:38.720013+00:00
-- url     : https://prove2.me/theorems/6547e8d5-bf1c-4a41-9dc9-370ec7069162
-- title:
--   Row 23 RH support: RH67156Slab16Fast09Block02
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_8e.hex_3c.Def_row23_rh_supp_RH67156Slab16Fast09Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156Slab16Fast09
theorem transition02 : runO cfg oc 2000 state04 = state08 := by
  decide +kernel
end RH67156Slab16Fast09
#print axioms RH67156Slab16Fast09.transition02


