-- Prove2me | Definitions.hex_02.hex_fc.Def_row23_rh_supp_RH66388FastPiece25Prefixes
-- name    : row23_rh_supp_RH66388FastPiece25Prefixes
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-13T22:34:52.398552+00:00
-- url     : https://prove2.me/theorems/02fcd224-2fb9-4ceb-92a4-2bd691e93936
-- title:
--   Row 23 RH support: RH66388FastPiece25Prefixes
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_8b.hex_06.Def_row23_rh_supp_RH66388FastPiece25Block01
import Definitions.hex_3f.hex_32.Def_row23_rh_supp_RH66388FastPiece25Block02
import Definitions.hex_7c.hex_05.Def_row23_rh_supp_RH66388FastPiece25Block03
import Definitions.hex_6f.hex_2d.Def_row23_rh_supp_RH66388FastPiece25Block04
import Definitions.hex_a3.hex_fe.Def_row23_rh_supp_RH66388FastPiece25Block05
import Definitions.hex_b7.hex_af.Def_row23_rh_supp_RH66388FastPiece25Block06
import Definitions.hex_24.hex_db.Def_row23_rh_supp_RH66388FastPiece25Block07
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH66388FastPiece25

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

end RH66388FastPiece25
#print axioms RH66388FastPiece25.prefix06
#print axioms RH66388FastPiece25.prefix07


