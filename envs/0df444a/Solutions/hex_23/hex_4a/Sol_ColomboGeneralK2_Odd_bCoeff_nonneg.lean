-- Prove2me | solution 1 for ColomboGeneralK2.Odd.bCoeff_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T01:34:50.749838+00:00
-- url     : https://prove2.me/submissions/1518c620-5fc8-493e-aff5-04e102edd606

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_be.hex_0d.Def_ColomboGeneralK2_OddBSplineRefinement
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section

theorem solution {n : Nat} [NeZero n] {K : Fin n → ℝ} (hK : Monotone K) (τ : ℝ)
    (i k : Nat) (hbound : i + k + 2 ≤ n) : 0 ≤ bCoeff K τ i k := by
  unfold bCoeff
  dsimp only
  split_ifs with h1 h2
  · norm_num
  · norm_num
  · have hip : i < insertPos K τ := not_le.mp h2
    have hpi : insertPos K τ ≤ i + k + 1 := not_lt.mp h1
    have hge : τ ≤ K ⟨i + k + 1, by omega⟩ := by
      by_contra hnot
      have hlt : K ⟨i + k + 1, by omega⟩ < τ := lt_of_not_ge hnot
      have hsub : Finset.Iic (⟨i + k + 1, by omega⟩ : Fin n) ⊆
          Finset.univ.filter (fun j : Fin n => K j < τ) := by
        intro j hj
        rw [Finset.mem_Iic, Fin.le_def] at hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt (hK hj) hlt⟩
      have hcard := Finset.card_le_card hsub
      rw [Fin.card_Iic] at hcard
      change _ ≤ insertPos K τ at hcard
      dsimp at hcard
      omega
    have hright : knotAt (insertKnot K τ) (i + k + 2) = K ⟨i + k + 1, by omega⟩ := by
      rw [show knotAt (insertKnot K τ) (i + k + 2) =
          insertKnot K τ ⟨i + k + 2, by omega⟩ from dif_pos (by omega)]
      unfold insertKnot
      rw [dif_neg (by change ¬ i + k + 2 < insertPos K τ; omega),
        dif_neg (by change i + k + 2 ≠ insertPos K τ; omega)]
      exact congrArg K (Fin.ext (by simp))
    rw [hright]
    refine div_nonneg (sub_nonneg.mpr hge) (sub_nonneg.mpr ?_)
    rw [show knotAt (insertKnot K τ) (i + 1) =
        insertKnot K τ ⟨i + 1, by omega⟩ from dif_pos (by omega)]
    unfold insertKnot
    split_ifs with ha1 ha2
    · exact hK (Fin.mk_le_mk.mpr (by dsimp; omega))
    · exact hge
    · exfalso; dsimp at ha1 ha2; omega
