-- Prove2me | solution 1 for BN.gridXMin_lt_a
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:01:21.683739+00:00
-- url     : https://prove2.me/submissions/dea351c9-a31e-4c88-9fec-ea52aa9f45b1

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
open Finset Filter Metric
noncomputable section
namespace BN
theorem _root_.solution {r c : ℕ} (hr : 0 < r) (a : Fin r → ℝ) (t : Fin c → ℝ) (i : Fin r) :
    gridXMin hr a t < a i := by
  have : (valuesFinset a t).min' (valuesFinset_nonempty hr a t) ≤ a i :=
    (valuesFinset a t).min'_le _ (mem_union_left _ (mem_image_of_mem _ (mem_univ _)))
  simp [gridXMin]; linarith
end BN
