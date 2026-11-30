-- Prove2me | solution 1 for BN.inv_fin_one_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:13:27.241852+00:00
-- url     : https://prove2.me/submissions/54a51cf1-9398-490d-938d-9347661e11c9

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
namespace BN
theorem _root_.solution (A : Matrix (Fin 1) (Fin 1) ℝ) (hA : A 0 0 ≠ 0) :
    A⁻¹ 0 0 = (A 0 0)⁻¹ := by
  have hdet : A.det ≠ 0 := by
    rwa [det_fin_one]
  have hmul := mul_nonsing_inv A (Ne.isUnit hdet)
  have hentry : (A * A⁻¹) 0 0 = 1 := by
    rw [hmul]
    rfl
  rw [Matrix.mul_apply, Fin.sum_univ_one] at hentry
  exact eq_inv_of_mul_eq_one_right hentry
end BN
