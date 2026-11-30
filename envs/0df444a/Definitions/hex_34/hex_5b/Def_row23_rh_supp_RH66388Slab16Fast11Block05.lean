-- Prove2me | Definitions.hex_34.hex_5b.Def_row23_rh_supp_RH66388Slab16Fast11Block05
-- name    : row23_rh_supp_RH66388Slab16Fast11Block05
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-13T22:47:39.296764+00:00
-- url     : https://prove2.me/theorems/345b723f-4110-4969-9ca6-e153109e698f
-- title:
--   Row 23 RH support: RH66388Slab16Fast11Block05
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_66.hex_77.Def_row23_rh_supp_RH66388Slab16Fast11Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH66388Slab16Fast11
theorem transition05 : runO cfg oc 2000 state16 = state20 := by
  decide +kernel
end RH66388Slab16Fast11
#print axioms RH66388Slab16Fast11.transition05


