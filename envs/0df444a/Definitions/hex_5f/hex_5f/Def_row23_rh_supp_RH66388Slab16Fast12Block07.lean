-- Prove2me | Definitions.hex_5f.hex_5f.Def_row23_rh_supp_RH66388Slab16Fast12Block07
-- name    : row23_rh_supp_RH66388Slab16Fast12Block07
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-13T22:48:28.824737+00:00
-- url     : https://prove2.me/theorems/5f5f298c-2881-4c37-8034-4640b6d4886c
-- title:
--   Row 23 RH support: RH66388Slab16Fast12Block07
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_47.hex_32.Def_row23_rh_supp_RH66388Slab16Fast12Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH66388Slab16Fast12
theorem transition07 : runO cfg oc 2000 state24 = state28 := by
  decide +kernel
end RH66388Slab16Fast12
#print axioms RH66388Slab16Fast12.transition07


