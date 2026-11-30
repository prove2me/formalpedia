-- Prove2me | Definitions.hex_5a.hex_4e.Def_row23_rh_supp_RH67156Slab16Fast12Block12
-- name    : row23_rh_supp_RH67156Slab16Fast12Block12
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T22:20:31.203968+00:00
-- url     : https://prove2.me/theorems/5a4ef205-c405-452b-a412-c8db9dcda9a1
-- title:
--   Row 23 RH support: RH67156Slab16Fast12Block12
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_44.hex_b8.Def_row23_rh_supp_RH67156Slab16Fast12Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156Slab16Fast12
theorem transition12 : runO cfg oc 1 state39 = state40 := by
  decide +kernel
end RH67156Slab16Fast12
#print axioms RH67156Slab16Fast12.transition12


