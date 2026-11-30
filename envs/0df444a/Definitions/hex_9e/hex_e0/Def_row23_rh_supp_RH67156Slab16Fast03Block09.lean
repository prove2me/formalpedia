-- Prove2me | Definitions.hex_9e.hex_e0.Def_row23_rh_supp_RH67156Slab16Fast03Block09
-- name    : row23_rh_supp_RH67156Slab16Fast03Block09
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T22:06:09.054977+00:00
-- url     : https://prove2.me/theorems/9ee09f1a-dda5-4e63-9535-0e767332d9ad
-- title:
--   Row 23 RH support: RH67156Slab16Fast03Block09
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
theorem transition09 : runO cfg oc 2000 state32 = state36 := by
  decide +kernel
end RH67156Slab16Fast03
#print axioms RH67156Slab16Fast03.transition09


