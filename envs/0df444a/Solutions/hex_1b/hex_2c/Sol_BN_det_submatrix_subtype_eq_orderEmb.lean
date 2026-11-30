-- Prove2me | solution 1 for BN.det_submatrix_subtype_eq_orderEmb
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:05:13.382136+00:00
-- url     : https://prove2.me/submissions/4b5f30d1-bc4a-40f3-a717-8b5df01812c6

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
import Theorems.hex_b3.hex_5d.Thm_BN_IsCompletelyPositive_submatrix


set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
variable {k p : ℕ}
open Finset
namespace BN
theorem _root_.solution {n : Type*}
    [Fintype n] [LinearOrder n] [DecidableEq n]
    (A : Matrix n n ℝ) (S : Finset n) :
    (A.submatrix (Subtype.val : {x // x ∈ S} → n) Subtype.val).det =
      (A.submatrix (S.orderEmbOfFin rfl) (S.orderEmbOfFin rfl)).det := by
  rw [← det_submatrix_equiv_self (S.orderIsoOfFin rfl).toEquiv]
  rfl
end BN
