-- Prove2me | solution 1 for BN.det_smul_row_col
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:53:36.216123+00:00
-- url     : https://prove2.me/submissions/4b11e770-a33e-4e6d-8272-13a3c46c8c9b

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_c5.hex_eb.Def_BN_TN_Truncated
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim

set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
variable {k p : ℕ}
open Finset
namespace BN
theorem _root_.solution {n : Type*} [Fintype n] [DecidableEq n]
    (u v : n → ℝ) (A : Matrix n n ℝ) :
    (of fun i j ↦ u i * v j * A i j).det =
      (∏ i, u i) * (∏ j, v j) * A.det := by
  have hfun :
      (of fun i j ↦ u i * v j * A i j) =
        of fun i j ↦ u i * (v j * A i j) := by
    ext i j
    ring
  have hcol : (of fun i j ↦ v j * A i j).det = (∏ j, v j) * A.det :=
    det_mul_row v A
  have hrow :
      (of fun i j ↦ u i * (v j * A i j)).det =
        (∏ i, u i) * (of fun i j ↦ v j * A i j).det :=
    det_mul_column u (of fun i j ↦ v j * A i j)
  rw [hfun, hrow, hcol]
  ring
end BN
