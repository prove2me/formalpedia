-- Prove2me | Definitions.hex_77.hex_cf.Def_row23_rh_supp_RH66388FastPiece18Block02
-- name    : row23_rh_supp_RH66388FastPiece18Block02
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-13T22:31:19.982893+00:00
-- url     : https://prove2.me/theorems/77cf7e2c-bafa-4060-bd29-8f6a6f88d9fb
-- title:
--   Row 23 RH support: RH66388FastPiece18Block02
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_6d.hex_48.Def_row23_rh_supp_RH66388FastPiece18Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH66388FastPiece18

theorem transition02 : runO cfg oc 4000 state08 = state16 := by
  decide +kernel
end RH66388FastPiece18
#print axioms RH66388FastPiece18.transition02


