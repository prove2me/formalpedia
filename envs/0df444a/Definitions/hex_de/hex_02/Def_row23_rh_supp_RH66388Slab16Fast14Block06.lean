-- Prove2me | Definitions.hex_de.hex_02.Def_row23_rh_supp_RH66388Slab16Fast14Block06
-- name    : row23_rh_supp_RH66388Slab16Fast14Block06
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-13T22:50:16.658205+00:00
-- url     : https://prove2.me/theorems/de0276c5-a76e-46b1-afe0-3988941b42ce
-- title:
--   Row 23 RH support: RH66388Slab16Fast14Block06
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_04.hex_dd.Def_row23_rh_supp_RH66388Slab16Fast14Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH66388Slab16Fast14
theorem transition06 : runO cfg oc 2000 state20 = state24 := by
  decide +kernel
end RH66388Slab16Fast14
#print axioms RH66388Slab16Fast14.transition06


