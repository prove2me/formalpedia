-- Prove2me | Definitions.hex_54.hex_86.Def_row23_rh_supp_RH67156FastPiece11Block07
-- name    : row23_rh_supp_RH67156FastPiece11Block07
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T21:14:02.681836+00:00
-- url     : https://prove2.me/theorems/54861efb-9857-48b4-8f35-dd1bfac55644
-- title:
--   Row 23 RH support: RH67156FastPiece11Block07
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_8d.hex_ea.Def_row23_rh_supp_RH67156FastPiece11Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156FastPiece11

theorem transition07 : runO cfg oc 1 state39 = state40 := by
  decide +kernel
end RH67156FastPiece11
#print axioms RH67156FastPiece11.transition07


