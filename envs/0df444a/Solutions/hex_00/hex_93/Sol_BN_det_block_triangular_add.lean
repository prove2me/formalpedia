-- Prove2me | solution 1 for BN.det_block_triangular_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:41:33.306042+00:00
-- url     : https://prove2.me/submissions/b865f4a7-6613-4f07-a027-ff009758436b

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

set_option autoImplicit true
open BN
open Matrix
variable {ι κ : Type*}
namespace BN
theorem _root_.solution {m n : ℕ}
    (M : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (hz : ∀ (i : Fin n) (j : Fin m), M (Fin.natAdd m i) (Fin.castAdd n j) = 0) :
    M.det =
      (M.submatrix (Fin.castAdd n) (Fin.castAdd n)).det *
        (M.submatrix (Fin.natAdd m) (Fin.natAdd m)).det := by
  let e : Fin m ⊕ Fin n ≃ Fin (m + n) := finSumFinEquiv
  have hdet : (M.submatrix e e).det = M.det := det_submatrix_equiv_self e M
  let A : Matrix (Fin m) (Fin m) ℝ := M.submatrix (Fin.castAdd n) (Fin.castAdd n)
  let B : Matrix (Fin m) (Fin n) ℝ := M.submatrix (Fin.castAdd n) (Fin.natAdd m)
  let D : Matrix (Fin n) (Fin n) ℝ := M.submatrix (Fin.natAdd m) (Fin.natAdd m)
  have hM : M.submatrix e e = fromBlocks A B 0 D := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => simp [A, e, submatrix_apply]
      | inr j => simp [B, e, submatrix_apply]
    | inr i =>
      cases j with
      | inl j => simp [e, submatrix_apply, hz]
      | inr j => simp [D, e, submatrix_apply]
  rw [← hdet, hM, det_fromBlocks_zero₂₁]
end BN
