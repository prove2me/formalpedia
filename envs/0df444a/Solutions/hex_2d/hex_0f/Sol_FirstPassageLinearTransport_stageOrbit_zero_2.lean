-- Prove2me | solution 2 for FirstPassageLinearTransport.stageOrbit_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:47:15.608589+00:00
-- url     : https://prove2.me/submissions/972481d0-96d3-435e-90bb-02a519b1cb05

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_f8.hex_ed.Def_FirstPassageLinearTransport_Parameters
import Definitions.hex_3f.hex_b0.Def_FirstPassageLinearTransport_VaryingDensity
import Definitions.hex_37.hex_c7.Def_FirstPassageLinearTransport_Bootstrap
set_option autoImplicit true
open FirstPassageLinearTransport
open scoped Real Topology BigOperators
noncomputable section
set_option maxHeartbeats 120000
theorem solution {r eta : ℝ} (p : StageSetup r eta) (n : ℕ) :
    stageOrbit p 0 n = n := by
  try intros
  first | rfl | trivial | simp | (ext; simp) | omega | norm_num | simp_all
