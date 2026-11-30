-- Prove2me | solution 1 for BN.smul_rotateTo_normalize_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:38:04.668672+00:00
-- url     : https://prove2.me/submissions/395153d6-3055-4599-8687-b9e699fc56cb

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Mathlib.Data.Fin.Tuple.Sort
import Definitions.hex_98.hex_5d.Def_BN_M_HalfPlane
import Theorems.hex_25.hex_55.Thm_BN_euclid_pos
import Theorems.hex_a4.hex_b3.Thm_BN_rotateTo_normalize_self

set_option autoImplicit true
open Matrix Filter
open scoped Matrix Topology
open BN
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
set_option linter.unusedSectionVars false
noncomputable section
namespace BN
theorem _root_.solution {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    (euclid v)⁻¹ • rotateTo (normalize v) v = z0 := by
  rw [rotateTo_normalize_self hv, smul_smul, inv_mul_cancel₀ (euclid_pos hv).ne',
    one_smul]
end BN
