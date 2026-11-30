-- Prove2me | Definitions.hex_47.hex_03.Def_row23_rh_supp_RH67156Slab16Fast09Block04
-- name    : row23_rh_supp_RH67156Slab16Fast09Block04
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T22:13:52.182355+00:00
-- url     : https://prove2.me/theorems/47039423-ef2a-46b0-a29f-acdb6e50f468
-- title:
--   Row 23 RH support: RH67156Slab16Fast09Block04
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_8e.hex_3c.Def_row23_rh_supp_RH67156Slab16Fast09Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156Slab16Fast09
theorem transition04 : runO cfg oc 2000 state12 = state16 := by
  decide +kernel
end RH67156Slab16Fast09
#print axioms RH67156Slab16Fast09.transition04


