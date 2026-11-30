-- Prove2me | solution 2 for ColomboGeneralK2.Odd.knotAt_eq_of_between
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:38:48.831029+00:00
-- url     : https://prove2.me/submissions/d3618e7d-5c05-4ed1-b23f-331ea901df84

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_be.hex_0d.Def_ColomboGeneralK2_OddBSplineRefinement
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_65.hex_7f.Def_ColomboGeneralK2_OddBSplineCollocation
import Theorems.hex_73.hex_6b.Thm_ColomboGeneralK2_Odd_card_fin_between
import Theorems.hex_9b.hex_e1.Thm_ColomboGeneralK2_Odd_insertPos_ge_of_le
import Theorems.hex_d1.hex_59.Thm_ColomboGeneralK2_Odd_insertPos_lt_of_lt
import Theorems.hex_c9.hex_b0.Thm_ColomboGeneralK2_Odd_knotAt_lt
import Theorems.hex_b9.hex_1a.Thm_ColomboGeneralK2_Odd_knotAt_mono
attribute [local simp] ColomboGeneralK2.Odd.knotAt_lt



set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {n : Nat} [NeZero n] {K : Fin n → ℝ} (hK : Monotone K)
    (τ : ℝ) {j : Nat} (hp : insertPos K τ ≤ j)
    (hj : j < insertPos K τ + eqCount K τ) (hjn : j < n) : knotAt K j = τ := by
  have hge : τ ≤ knotAt K j := by
    rw [knotAt_lt K j hjn]
    exact insertPos_ge_of_le hK τ (i := ⟨j, hjn⟩) hp
  have hle : knotAt K j ≤ τ := by
    by_contra hgt
    have hτlt : τ < knotAt K j := lt_of_not_ge hgt
    have hsub : (Finset.univ.filter (fun i : Fin n => K i = τ)) ⊆
        Finset.univ.filter (fun i : Fin n => insertPos K τ ≤ (i : Nat) ∧ (i : Nat) < j) := by
      intro i hi
      have hiτ : K i = τ := (Finset.mem_filter.mp hi).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      constructor
      · by_contra hnoti
        have hK : K i < τ := insertPos_lt_of_lt hK τ (lt_of_not_ge hnoti)
        exact (ne_of_lt hK) hiτ
      · by_contra hnoti
        have hji : j ≤ (i : Nat) := le_of_not_gt hnoti
        have hmono : knotAt K j ≤ knotAt K (i : Nat) := knotAt_mono hK hji
        rw [knotAt_lt K (i : Nat) i.isLt, hiτ] at hmono
        exact not_lt_of_ge hmono hτlt
    have hcard : (Finset.univ.filter (fun i : Fin n => insertPos K τ ≤ (i : Nat) ∧ (i : Nat) < j)).card =
        j - insertPos K τ := by
      exact card_fin_between hp (le_of_lt hjn)
    have hcardle : eqCount K τ ≤ j - insertPos K τ := by
      unfold eqCount
      rw [← hcard]
      exact Finset.card_le_card hsub
    omega
  exact le_antisymm hle hge
end ColomboGeneralK2.Odd
