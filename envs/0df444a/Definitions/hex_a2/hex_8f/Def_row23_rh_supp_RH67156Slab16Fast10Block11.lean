-- Prove2me | Definitions.hex_a2.hex_8f.Def_row23_rh_supp_RH67156Slab16Fast10Block11
-- name    : row23_rh_supp_RH67156Slab16Fast10Block11
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T22:17:09.708621+00:00
-- url     : https://prove2.me/theorems/a28f6e4f-47b6-49e1-a7d9-bee2cb451a26
-- title:
--   Row 23 RH support: RH67156Slab16Fast10Block11
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_c8.hex_d1.Def_row23_rh_supp_RH67156Slab16Fast10Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156Slab16Fast10
theorem transition11 : runO cfg oc 499 state38 = state39 := by
  decide +kernel
end RH67156Slab16Fast10
#print axioms RH67156Slab16Fast10.transition11


