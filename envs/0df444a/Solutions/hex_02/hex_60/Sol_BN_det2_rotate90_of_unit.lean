-- Prove2me | solution 1 for BN.det2_rotate90_of_unit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:48:56.6067+00:00
-- url     : https://prove2.me/submissions/3e99553b-2a16-47c1-97a7-c3dbf5c30c3f

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Mathlib.Data.Fin.Tuple.Sort
import Definitions.hex_98.hex_5d.Def_BN_M_HalfPlane
import Theorems.hex_07.hex_d5.Thm_BN_det2_rotate90

set_option autoImplicit true
open Matrix Filter
open scoped Matrix Topology
open BN
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 400000
namespace BN
theorem _root_.solution {u : Fin 2 → ℝ} (hu : u ⬝ᵥ u = 1) :
    det2 u (rotate90 u) = 1 := by
  rw [det2_rotate90, hu]
end BN
