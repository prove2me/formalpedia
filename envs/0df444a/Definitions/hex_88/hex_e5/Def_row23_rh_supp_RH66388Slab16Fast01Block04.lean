-- Prove2me | Definitions.hex_88.hex_e5.Def_row23_rh_supp_RH66388Slab16Fast01Block04
-- name    : row23_rh_supp_RH66388Slab16Fast01Block04
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-13T22:40:25.775394+00:00
-- url     : https://prove2.me/theorems/88e5da32-d289-4732-9e11-96c99d5fba9b
-- title:
--   Row 23 RH support: RH66388Slab16Fast01Block04
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_28.hex_4e.Def_row23_rh_supp_RH66388Slab16Fast01Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH66388Slab16Fast01
theorem transition04 : runO cfg oc 2000 state12 = state16 := by
  decide +kernel
end RH66388Slab16Fast01
#print axioms RH66388Slab16Fast01.transition04


