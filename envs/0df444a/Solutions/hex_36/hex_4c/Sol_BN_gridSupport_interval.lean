-- Prove2me | solution 1 for BN.gridSupport_interval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:33:23.514606+00:00
-- url     : https://prove2.me/submissions/9dfc5a50-4c42-43cd-8c37-ecf508ab6f36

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
import Theorems.hex_06.hex_58.Thm_BN_gridPt_mono

set_option autoImplicit true
open BN
open Matrix
variable {ι κ : Type*}
open Finset Filter Metric
noncomputable section
namespace BN
theorem _root_.solution {r c : ℕ} (hr : 0 < r) (a : Fin r → ℝ) (t : Fin c → ℝ)
    {N : ℕ} (_hN : 0 < N) (i : Fin r) (j : Fin c)
    (hne : (gridSupport hr a t N i j).Nonempty) :
    gridSupport hr a t N i j =
      Icc (min' (gridSupport hr a t N i j) hne) (max' (gridSupport hr a t N i j) hne) := by
  ext k
  simp only [gridSupport, mem_filter, mem_univ, true_and, mem_Icc]
  constructor
  · intro hk
    exact ⟨(gridSupport hr a t N i j).min'_le _ (by simpa [gridSupport] using hk),
      (gridSupport hr a t N i j).le_max' _ (by simpa [gridSupport] using hk)⟩
  · intro ⟨hkmin, hkmax⟩
    have hmin := min'_mem (gridSupport hr a t N i j) hne
    have hmax := max'_mem (gridSupport hr a t N i j) hne
    simp only [gridSupport, mem_filter, mem_univ, true_and] at hmin hmax
    have hx := gridPt_mono hr a t N
    exact ⟨le_trans hmin.1 (hx hkmin), le_trans (hx hkmax) hmax.2⟩
end BN
