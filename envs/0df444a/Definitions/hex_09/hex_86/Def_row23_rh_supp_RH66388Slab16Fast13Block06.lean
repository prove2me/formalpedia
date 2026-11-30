-- Prove2me | Definitions.hex_09.hex_86.Def_row23_rh_supp_RH66388Slab16Fast13Block06
-- name    : row23_rh_supp_RH66388Slab16Fast13Block06
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-13T22:49:27.593208+00:00
-- url     : https://prove2.me/theorems/0986691e-d9bf-4296-90ab-57ea277f3ee3
-- title:
--   Row 23 RH support: RH66388Slab16Fast13Block06
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_a3.hex_e3.Def_row23_rh_supp_RH66388Slab16Fast13Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH66388Slab16Fast13
theorem transition06 : runO cfg oc 2000 state20 = state24 := by
  decide +kernel
end RH66388Slab16Fast13
#print axioms RH66388Slab16Fast13.transition06


