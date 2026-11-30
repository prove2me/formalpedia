-- Prove2me | Definitions.hex_23.hex_75.Def_row23_rh_supp_RH66388Slab16Fast09Block03
-- name    : row23_rh_supp_RH66388Slab16Fast09Block03
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-13T22:45:35.425691+00:00
-- url     : https://prove2.me/theorems/2375bcc1-151a-4921-adff-9de534ff9283
-- title:
--   Row 23 RH support: RH66388Slab16Fast09Block03
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_0b.hex_f7.Def_row23_rh_supp_RH66388Slab16Fast09Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH66388Slab16Fast09
theorem transition03 : runO cfg oc 2000 state08 = state12 := by
  decide +kernel
end RH66388Slab16Fast09
#print axioms RH66388Slab16Fast09.transition03


