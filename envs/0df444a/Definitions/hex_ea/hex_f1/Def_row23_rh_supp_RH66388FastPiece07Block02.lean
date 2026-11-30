-- Prove2me | Definitions.hex_ea.hex_f1.Def_row23_rh_supp_RH66388FastPiece07Block02
-- name    : row23_rh_supp_RH66388FastPiece07Block02
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-13T22:25:29.119721+00:00
-- url     : https://prove2.me/theorems/eaf1610c-c4bd-4c0b-8337-a150092e2f4d
-- title:
--   Row 23 RH support: RH66388FastPiece07Block02
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_26.hex_f9.Def_row23_rh_supp_RH66388FastPiece07Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH66388FastPiece07

theorem transition02 : runO cfg oc 4000 state08 = state16 := by
  decide +kernel
end RH66388FastPiece07
#print axioms RH66388FastPiece07.transition02


