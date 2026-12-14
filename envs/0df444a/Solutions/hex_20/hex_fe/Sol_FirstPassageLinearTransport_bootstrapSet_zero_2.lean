-- Prove2me | solution 2 for FirstPassageLinearTransport.bootstrapSet_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:47:35.806295+00:00
-- url     : https://prove2.me/submissions/8e64b29d-6625-4caf-9851-be1d38571153

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_f8.hex_ed.Def_FirstPassageLinearTransport_Parameters
import Definitions.hex_3f.hex_b0.Def_FirstPassageLinearTransport_VaryingDensity
import Definitions.hex_37.hex_c7.Def_FirstPassageLinearTransport_Bootstrap
set_option autoImplicit true
open FirstPassageLinearTransport
open scoped Real Topology BigOperators
noncomputable section
set_option maxHeartbeats 120000
theorem solution {r eta : ℝ} (p : StageSetup r eta) :
    bootstrapSet p 0 = extendedWindow p := by
  try intros
  first | rfl | trivial | simp | (ext; simp) | omega | norm_num | simp_all
