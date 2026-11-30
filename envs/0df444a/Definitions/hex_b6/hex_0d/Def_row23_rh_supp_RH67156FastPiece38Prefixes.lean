-- Prove2me | Definitions.hex_b6.hex_0d.Def_row23_rh_supp_RH67156FastPiece38Prefixes
-- name    : row23_rh_supp_RH67156FastPiece38Prefixes
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-21T21:48:28.989839+00:00
-- url     : https://prove2.me/theorems/b60ddc81-f4a8-4fc3-948f-a86a6a64add9
-- title:
--   Row 23 RH support: RH67156FastPiece38Prefixes
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_7f.hex_8f.Def_row23_rh_supp_RH67156FastPiece38Block01
import Definitions.hex_ef.hex_33.Def_row23_rh_supp_RH67156FastPiece38Block02
import Definitions.hex_b0.hex_dc.Def_row23_rh_supp_RH67156FastPiece38Block03
import Definitions.hex_21.hex_b2.Def_row23_rh_supp_RH67156FastPiece38Block04
import Definitions.hex_9b.hex_c9.Def_row23_rh_supp_RH67156FastPiece38Block05
import Definitions.hex_cb.hex_16.Def_row23_rh_supp_RH67156FastPiece38Block06
import Definitions.hex_ed.hex_ee.Def_row23_rh_supp_RH67156FastPiece38Block07
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH67156FastPiece38

theorem prefix01 : runO cfg oc 4000 state00 = state08 := transition01

theorem prefix02 : runO cfg oc 8000 state00 = state16 := by
  calc
    runO cfg oc 8000 state00 = runO cfg oc 4000 (runO cfg oc 4000 state00) := by
      simpa only using RH65000ExtendedSlab.runO_add cfg oc 4000 4000 state00
    _ = state16 := by rw [prefix01, transition02]

theorem prefix03 : runO cfg oc 12000 state00 = state24 := by
  calc
    runO cfg oc 12000 state00 = runO cfg oc 4000 (runO cfg oc 8000 state00) := by
      simpa only using RH65000ExtendedSlab.runO_add cfg oc 8000 4000 state00
    _ = state24 := by rw [prefix02, transition03]

theorem prefix04 : runO cfg oc 16000 state00 = state32 := by
  calc
    runO cfg oc 16000 state00 = runO cfg oc 4000 (runO cfg oc 12000 state00) := by
      simpa only using RH65000ExtendedSlab.runO_add cfg oc 12000 4000 state00
    _ = state32 := by rw [prefix03, transition04]

theorem prefix05 : runO cfg oc 19000 state00 = state38 := by
  calc
    runO cfg oc 19000 state00 = runO cfg oc 3000 (runO cfg oc 16000 state00) := by
      simpa only using RH65000ExtendedSlab.runO_add cfg oc 16000 3000 state00
    _ = state38 := by rw [prefix04, transition05]

theorem prefix06 : runO cfg oc 19498 state00 = state39 := by
  calc
    runO cfg oc 19498 state00 = runO cfg oc 498 (runO cfg oc 19000 state00) := by
      simpa only using RH65000ExtendedSlab.runO_add cfg oc 19000 498 state00
    _ = state39 := by rw [prefix05, transition06]

theorem prefix07 : runO cfg oc 19499 state00 = state40 := by
  calc
    runO cfg oc 19499 state00 = runO cfg oc 1 (runO cfg oc 19498 state00) := by
      simpa only using RH65000ExtendedSlab.runO_add cfg oc 19498 1 state00
    _ = state40 := by rw [prefix06, transition07]

end RH67156FastPiece38
#print axioms RH67156FastPiece38.prefix06
#print axioms RH67156FastPiece38.prefix07


