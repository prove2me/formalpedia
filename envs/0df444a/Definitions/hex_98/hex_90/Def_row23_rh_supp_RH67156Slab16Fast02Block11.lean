-- Prove2me | Definitions.hex_98.hex_90.Def_row23_rh_supp_RH67156Slab16Fast02Block11
-- name    : row23_rh_supp_RH67156Slab16Fast02Block11
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T21:58:16.349912+00:00
-- url     : https://prove2.me/theorems/98909604-9e1d-4674-aa44-48473e25c7e3
-- title:
--   Row 23 RH support: RH67156Slab16Fast02Block11
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_ea.hex_3c.Def_row23_rh_supp_RH67156Slab16Fast02Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156Slab16Fast02
theorem transition11 : runO cfg oc 499 state38 = state39 := by
  decide +kernel
end RH67156Slab16Fast02
#print axioms RH67156Slab16Fast02.transition11


