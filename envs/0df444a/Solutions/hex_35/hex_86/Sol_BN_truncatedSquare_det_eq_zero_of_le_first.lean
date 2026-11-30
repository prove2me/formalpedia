-- Prove2me | solution 1 for BN.truncatedSquare_det_eq_zero_of_le_first
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:01:55.78252+00:00
-- url     : https://prove2.me/submissions/7020519a-996f-4e4e-9d31-05f532750d77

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
import Theorems.hex_ee.hex_91.Thm_BN_truncatedSquare_eq_zero_of_le

set_option autoImplicit true
open BN
open Matrix
variable {ι κ : Type*}
namespace BN
theorem _root_.solution {n : ℕ} [NeZero n] {a t : Fin n → ℝ}
    (ha : Monotone a) (h : t 0 ≤ a 0) :
    (truncatedSquare a t).det = 0 := by
  refine det_eq_zero_of_column_eq_zero 0 fun i => ?_
  have : t 0 ≤ a i := h.trans (ha (Fin.zero_le i))
  simpa [truncatedSquare_apply] using truncatedSquare_eq_zero_of_le this
end BN
