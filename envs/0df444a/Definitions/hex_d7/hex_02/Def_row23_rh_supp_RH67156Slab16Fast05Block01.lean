-- Prove2me | Definitions.hex_d7.hex_02.Def_row23_rh_supp_RH67156Slab16Fast05Block01
-- name    : row23_rh_supp_RH67156Slab16Fast05Block01
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T22:07:19.866405+00:00
-- url     : https://prove2.me/theorems/d7028be4-7dd6-432b-98a4-71b6cb945abc
-- title:
--   Row 23 RH support: RH67156Slab16Fast05Block01
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_3c.hex_9b.Def_row23_rh_supp_RH67156Slab16Fast05Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156Slab16Fast05
theorem transition01 : runO cfg oc 2000 state00 = state04 := by
  decide +kernel
end RH67156Slab16Fast05
#print axioms RH67156Slab16Fast05.transition01


