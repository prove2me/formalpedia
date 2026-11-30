-- Prove2me | solution 1 for BN.euclid_rotate90_of_unit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:50:17.878146+00:00
-- url     : https://prove2.me/submissions/eb9dd89c-fdd1-412c-856a-38c6d533d392

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Mathlib.Data.Fin.Tuple.Sort
import Definitions.hex_98.hex_5d.Def_BN_M_HalfPlane
import Theorems.hex_26.hex_f8.Thm_BN_rotate90_inner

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
    euclid (rotate90 u) = 1 := by
  rw [euclid, rotate90_inner, hu, Real.sqrt_one]
end BN
