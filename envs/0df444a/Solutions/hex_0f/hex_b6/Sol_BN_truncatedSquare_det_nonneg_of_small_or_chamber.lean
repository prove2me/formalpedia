-- Prove2me | solution 1 for BN.truncatedSquare_det_nonneg_of_small_or_chamber
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:40:48.607508+00:00
-- url     : https://prove2.me/submissions/0c3f92c8-36c5-4616-b26b-8a4dcd305d51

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
import Theorems.hex_90.hex_fd.Thm_BN_truncatedSquare_det_two
import Theorems.hex_8d.hex_4f.Thm_BN_truncatedSquare_eq_unrestrictedSquare
import Theorems.hex_c1.hex_32.Thm_BN_truncatedSquare_det_one
import Theorems.hex_a6.hex_66.Thm_BN_unrestrictedSquare_det_nonneg_chamber
import Theorems.hex_35.hex_86.Thm_BN_truncatedSquare_det_eq_zero_of_le_first
import Theorems.hex_a1.hex_9a.Thm_BN_truncatedSquare_det_three

set_option autoImplicit true
open BN
open Matrix
variable {ι κ : Type*}
namespace BN
theorem _root_.solution {n : ℕ}
    {a t : Fin n → ℝ} (ha : Monotone a) (ht : Monotone t)
    (h : n ≤ 3 ∨ (∃ _ : NeZero n, t 0 ≤ a 0) ∨
      (∃ _ : NeZero n, a (finLast n) ≤ t 0)) :
    0 ≤ (truncatedSquare a t).det := by
  rcases h with hn | ⟨_, hcol⟩ | ⟨_, hch⟩
  · match n with
    | 0 => simp [det_eq_one_of_card_eq_zero (Fintype.card_fin 0)]
    | 1 => exact truncatedSquare_det_one
    | 2 => exact truncatedSquare_det_two (ha (Fin.zero_le 1)) (ht (Fin.zero_le 1))
    | 3 => exact truncatedSquare_det_three ha ht
    | n + 4 => omega
  · exact (truncatedSquare_det_eq_zero_of_le_first ha hcol).symm.le
  · rw [truncatedSquare_eq_unrestrictedSquare ha ht hch]
    rcases n with _ | n
    · simp [det_eq_one_of_card_eq_zero (Fintype.card_fin 0)]
    exact unrestrictedSquare_det_nonneg_chamber ha ht (Or.inr ⟨inferInstance, hch⟩)
end BN
