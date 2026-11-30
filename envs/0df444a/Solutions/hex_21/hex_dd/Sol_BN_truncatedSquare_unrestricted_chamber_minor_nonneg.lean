-- Prove2me | solution 1 for BN.truncatedSquare_unrestricted_chamber_minor_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:10:08.070211+00:00
-- url     : https://prove2.me/submissions/7c711be4-2990-4176-a8ee-b2a273a371c5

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
import Theorems.hex_f6.hex_e6.Thm_BN_le_finLast
import Theorems.hex_8d.hex_4f.Thm_BN_truncatedSquare_eq_unrestrictedSquare
import Theorems.hex_8a.hex_35.Thm_BN_unrestrictedSquare_submatrix_eq
import Theorems.hex_a6.hex_66.Thm_BN_unrestrictedSquare_det_nonneg_chamber

set_option autoImplicit true
open BN
open Matrix
variable {ι κ : Type*}
namespace BN
theorem _root_.solution {k n : ℕ} [NeZero k]
    {a t : Fin k → ℝ} (ha : Monotone a) (ht : Monotone t)
    (h : a (finLast k) ≤ t 0) (I J : Fin n → Fin k)
    (hI : Monotone I) (hJ : Monotone J) :
    0 ≤ ((truncatedSquare a t).submatrix I J).det := by
  rw [truncatedSquare_eq_unrestrictedSquare ha ht h, unrestrictedSquare_submatrix_eq]
  refine unrestrictedSquare_det_nonneg_chamber (ha.comp hI) (ht.comp hJ) ?_
  rcases n with _ | n
  · exact Or.inl rfl
  · refine Or.inr ⟨inferInstance, ?_⟩
    have hIlast : I (finLast (n + 1)) ≤ finLast k := le_finLast _
    have hJ0 : (0 : Fin k) ≤ J 0 := Fin.zero_le _
    exact (ha hIlast).trans (h.trans (ht hJ0))
end BN
