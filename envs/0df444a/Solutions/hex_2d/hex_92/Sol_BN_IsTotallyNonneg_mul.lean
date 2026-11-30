-- Prove2me | solution 1 for BN.IsTotallyNonneg.mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:30:22.162515+00:00
-- url     : https://prove2.me/submissions/3761cafc-3abb-4602-b062-c2ba802bb1bb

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
import Theorems.hex_c3.hex_ed.Thm_BN_det_mul_eq_sum_strictMono

set_option autoImplicit true
open BN
open Matrix
variable {ι κ : Type*}
open Finset Filter Metric
noncomputable section
namespace BN
namespace IsTotallyNonneg
theorem _root_.solution {l m n : Type*}
    [LinearOrder l] [LinearOrder m] [LinearOrder n]
    [Fintype m] [DecidableEq m]
    {A : Matrix l m ℝ} {B : Matrix m n ℝ}
    (hA : IsTotallyNonneg A) (hB : IsTotallyNonneg B) :
    IsTotallyNonneg (A * B) := by
  intro k I J hI hJ
  let e : Fin (Fintype.card m) ≃o m := monoEquivOfFin m rfl
  have hre : (A * B).submatrix I J =
      A.submatrix I e * B.submatrix (e : Fin (Fintype.card m) → m) J := by
    ext i j
    simp only [submatrix_apply, mul_apply]
    exact (e.toEquiv.sum_comp fun x => A (I i) x * B x (J j)).symm
  rw [hre, det_mul_eq_sum_strictMono]
  refine sum_nonneg fun S _ =>
    mul_nonneg (hA k I (e ∘ S.1) hI (e.strictMono.comp S.2))
      (hB k (e ∘ S.1) J (e.strictMono.comp S.2) hJ)
end IsTotallyNonneg
end BN
