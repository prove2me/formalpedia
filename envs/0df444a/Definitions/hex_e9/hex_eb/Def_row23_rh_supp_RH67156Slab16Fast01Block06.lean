-- Prove2me | Definitions.hex_e9.hex_eb.Def_row23_rh_supp_RH67156Slab16Fast01Block06
-- name    : row23_rh_supp_RH67156Slab16Fast01Block06
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T21:54:14.244767+00:00
-- url     : https://prove2.me/theorems/e9ebc34b-da7f-4382-b93c-561b5f5269f5
-- title:
--   Row 23 RH support: RH67156Slab16Fast01Block06
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_c5.hex_f2.Def_row23_rh_supp_RH67156Slab16Fast01Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156Slab16Fast01
theorem transition06 : runO cfg oc 2000 state20 = state24 := by
  decide +kernel
end RH67156Slab16Fast01
#print axioms RH67156Slab16Fast01.transition06


