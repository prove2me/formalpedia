-- Prove2me | Definitions.hex_bf.hex_9b.Def_row23_rh_supp_RH66388Slab16Fast07Block06
-- name    : row23_rh_supp_RH66388Slab16Fast07Block06
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-13T22:44:32.395017+00:00
-- url     : https://prove2.me/theorems/bf9b8ba2-d414-42a1-9aed-2fe506a7d10d
-- title:
--   Row 23 RH support: RH66388Slab16Fast07Block06
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_04.hex_8e.Def_row23_rh_supp_RH66388Slab16Fast07Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH66388Slab16Fast07
theorem transition06 : runO cfg oc 2000 state20 = state24 := by
  decide +kernel
end RH66388Slab16Fast07
#print axioms RH66388Slab16Fast07.transition06


