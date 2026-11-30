-- Prove2me | Definitions.hex_18.hex_a8.Def_row23_rh_supp_RH66388FastPiece06Prefixes
-- name    : row23_rh_supp_RH66388FastPiece06Prefixes
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-13T22:25:57.605821+00:00
-- url     : https://prove2.me/theorems/18a80e8c-494c-484f-b91e-c11af590dd5d
-- title:
--   Row 23 RH support: RH66388FastPiece06Prefixes
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_f5.hex_f4.Def_row23_rh_supp_RH66388FastPiece06Block01
import Definitions.hex_ea.hex_8a.Def_row23_rh_supp_RH66388FastPiece06Block02
import Definitions.hex_69.hex_74.Def_row23_rh_supp_RH66388FastPiece06Block03
import Definitions.hex_f6.hex_21.Def_row23_rh_supp_RH66388FastPiece06Block04
import Definitions.hex_ef.hex_5d.Def_row23_rh_supp_RH66388FastPiece06Block05
import Definitions.hex_84.hex_e9.Def_row23_rh_supp_RH66388FastPiece06Block06
import Definitions.hex_35.hex_9a.Def_row23_rh_supp_RH66388FastPiece06Block07
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
noncomputable section
open ArbEcon ArbEcon.Off
namespace RH66388FastPiece06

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

end RH66388FastPiece06
#print axioms RH66388FastPiece06.prefix06
#print axioms RH66388FastPiece06.prefix07


