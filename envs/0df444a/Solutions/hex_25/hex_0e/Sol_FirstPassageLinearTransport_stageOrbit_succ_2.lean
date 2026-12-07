-- Prove2me | solution 2 for FirstPassageLinearTransport.stageOrbit_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:17:54.714127+00:00
-- url     : https://prove2.me/submissions/a8d002d3-b1e9-45cf-8057-294e5f8186c9

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_f8.hex_ed.Def_FirstPassageLinearTransport_Parameters
import Definitions.hex_3f.hex_b0.Def_FirstPassageLinearTransport_VaryingDensity
import Definitions.hex_37.hex_c7.Def_FirstPassageLinearTransport_Bootstrap
set_option autoImplicit true
open FirstPassageLinearTransport
open scoped Real Topology BigOperators
noncomputable section
theorem solution {r eta : ℝ} (p : StageSetup r eta) (R n : ℕ) :
    stageOrbit p (R + 1) n = stageOrbit p R (stageMap p n) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
