-- Prove2me | solution 1 for BN.truncatedSquare_det_eq_zero_of_first_col
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:09:41.689015+00:00
-- url     : https://prove2.me/submissions/8fafe383-315a-4077-b6ef-5dbaa1066b13

import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Basic
import Definitions.hex_c5.hex_eb.Def_BN_TN_Truncated
import Theorems.hex_06.hex_61.Thm_BN_truncatedSquare_column_zero

set_option autoImplicit true
open BN
open Matrix
variable {ι κ : Type*}
namespace BN
theorem _root_.solution {k r : ℕ} [NeZero k] [NeZero r]
    {a t : Fin k → ℝ} (ha : Monotone a) (h : t 0 < a 0)
    (I : Fin r → Fin k) (J : Fin r → Fin k) (hJ : J 0 = 0) :
    ((truncatedSquare a t).submatrix I J).det = 0 := by
  refine det_eq_zero_of_column_eq_zero 0 fun i => ?_
  rw [submatrix_apply, hJ, truncatedSquare_column_zero ha h]
end BN
