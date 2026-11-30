-- Prove2me | Definitions.hex_25.hex_9a.Def_row23_rh_supp_RH67156Slab16Fast03Block04
-- name    : row23_rh_supp_RH67156Slab16Fast03Block04
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T22:05:54.312319+00:00
-- url     : https://prove2.me/theorems/259abb85-0b23-48e6-8620-c6f8434a6f9c
-- title:
--   Row 23 RH support: RH67156Slab16Fast03Block04
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_94.hex_29.Def_row23_rh_supp_RH67156Slab16Fast03Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156Slab16Fast03
theorem transition04 : runO cfg oc 2000 state12 = state16 := by
  decide +kernel
end RH67156Slab16Fast03
#print axioms RH67156Slab16Fast03.transition04


