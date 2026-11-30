-- Prove2me | Definitions.hex_65.hex_14.Def_row23_rh_supp_RH66388Slab16Fast15Block07
-- name    : row23_rh_supp_RH66388Slab16Fast15Block07
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-13T22:50:39.999061+00:00
-- url     : https://prove2.me/theorems/651420ec-07b2-4cbb-9cb6-aae933474bf6
-- title:
--   Row 23 RH support: RH66388Slab16Fast15Block07
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_05.hex_37.Def_row23_rh_supp_RH66388Slab16Fast15Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH66388Slab16Fast15
theorem transition07 : runO cfg oc 2000 state24 = state28 := by
  decide +kernel
end RH66388Slab16Fast15
#print axioms RH66388Slab16Fast15.transition07


