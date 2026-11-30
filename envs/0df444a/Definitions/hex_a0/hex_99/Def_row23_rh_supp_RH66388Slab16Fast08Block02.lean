-- Prove2me | Definitions.hex_a0.hex_99.Def_row23_rh_supp_RH66388Slab16Fast08Block02
-- name    : row23_rh_supp_RH66388Slab16Fast08Block02
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-13T22:44:56.386021+00:00
-- url     : https://prove2.me/theorems/a099588a-1aba-486e-8cb4-e90759d1bcae
-- title:
--   Row 23 RH support: RH66388Slab16Fast08Block02
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_7f.hex_f8.Def_row23_rh_supp_RH66388Slab16Fast08Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH66388Slab16Fast08
theorem transition02 : runO cfg oc 2000 state04 = state08 := by
  decide +kernel
end RH66388Slab16Fast08
#print axioms RH66388Slab16Fast08.transition02


