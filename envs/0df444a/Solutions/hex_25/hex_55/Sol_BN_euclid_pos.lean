-- Prove2me | solution 1 for BN.euclid_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:07:19.597669+00:00
-- url     : https://prove2.me/submissions/61329071-0000-406f-b1b8-8f74ff887ce1

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Mathlib.Data.Fin.Tuple.Sort
import Definitions.hex_98.hex_5d.Def_BN_M_HalfPlane
import Theorems.hex_32.hex_9e.Thm_BN_euclid_nonneg
import Theorems.hex_86.hex_f9.Thm_BN_euclid_eq_zero

set_option autoImplicit true
open Matrix Filter
open scoped Matrix Topology
open BN
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
set_option linter.unusedSectionVars false
noncomputable section
namespace BN
theorem _root_.solution {w : Fin 2 → ℝ} (hw : w ≠ 0) : 0 < euclid w :=
  lt_of_le_of_ne (euclid_nonneg w) (Ne.symm (mt (euclid_eq_zero w).1 hw))
end BN
