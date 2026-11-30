-- Prove2me | solution 3 for BN.gridPt_mono
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T07:42:54.885396+00:00
-- url     : https://prove2.me/submissions/f75dea06-df5f-472d-a6f9-b475e4dab597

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

theorem solution {r c : ℕ} (hr : 0 < r) (a : Fin r → ℝ) (t : Fin c → ℝ) (N : ℕ) :
    Monotone (gridPt hr a t N) := by
  intro k l hkl
  unfold gridPt
  have hd : 0 ≤ gridDelta hr a t N := by
    unfold gridDelta gridXMax gridXMin
    apply div_nonneg _ (Nat.cast_nonneg N)
    have := Finset.min'_le_max' (valuesFinset a t) (valuesFinset_nonempty hr a t)
    linarith
  have hkl' : (k.val : ℝ) ≤ l.val := by exact_mod_cast hkl
  nlinarith

