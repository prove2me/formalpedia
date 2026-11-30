-- Prove2me | Definitions.hex_f2.hex_c3.Def_row23_rh_supp_RH67156Slab16Fast12Block10
-- name    : row23_rh_supp_RH67156Slab16Fast12Block10
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T22:20:11.988629+00:00
-- url     : https://prove2.me/theorems/f2c33772-1921-44d1-a4e2-9f73b978d4a5
-- title:
--   Row 23 RH support: RH67156Slab16Fast12Block10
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
theorem transition10 : runO cfg oc 1000 state36 = state38 := by
  decide +kernel
end RH67156Slab16Fast12
#print axioms RH67156Slab16Fast12.transition10


