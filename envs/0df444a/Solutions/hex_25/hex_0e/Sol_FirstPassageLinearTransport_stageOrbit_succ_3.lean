-- Prove2me | solution 3 for FirstPassageLinearTransport.stageOrbit_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:37:33.249908+00:00
-- url     : https://prove2.me/submissions/88dd10d4-df2b-492c-b31e-21ddd210d300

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold stageOrbit; try unfold stageMap; first | rfl | omega | ring | norm_num | simp_all | grind)
