-- Prove2me | solution 1 for ColomboGeneralK2.Odd.knotAt_gt_of_ge_add
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T01:34:22.043127+00:00
-- url     : https://prove2.me/submissions/a720adb1-c5a2-433b-a5ec-4a782b7cc2de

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
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section

theorem solution {n : Nat} [NeZero n] {K : Fin n → ℝ} (hK : Monotone K)
    (τ : ℝ) {j : Nat} (hjn : j < n)
    (hpq : insertPos K τ + eqCount K τ ≤ j) : τ < knotAt K j := by
  rw [show knotAt K j = K ⟨j, hjn⟩ from dif_pos hjn]
  by_contra hnot
  have hle : K ⟨j, hjn⟩ ≤ τ := le_of_not_gt hnot
  have hdis : Disjoint (Finset.univ.filter (fun i : Fin n => K i < τ))
      (Finset.univ.filter (fun i : Fin n => K i = τ)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    exact (ne_of_lt (Finset.mem_filter.mp hi1).2) (Finset.mem_filter.mp hi2).2
  have hunion : Finset.univ.filter (fun i : Fin n => K i < τ) ∪
      Finset.univ.filter (fun i : Fin n => K i = τ) =
      Finset.univ.filter (fun i : Fin n => K i ≤ τ) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro (⟨_, h1⟩ | ⟨_, h2⟩)
      · exact ⟨Finset.mem_univ _, le_of_lt h1⟩
      · exact ⟨Finset.mem_univ _, le_of_eq h2⟩
    · rintro ⟨_, hle'⟩
      rcases lt_or_eq_of_le hle' with h1 | h2
      · exact Or.inl ⟨Finset.mem_univ _, h1⟩
      · exact Or.inr ⟨Finset.mem_univ _, h2⟩
  have hsum : insertPos K τ + eqCount K τ =
      (Finset.univ.filter (fun i : Fin n => K i ≤ τ)).card := by
    unfold insertPos eqCount
    rw [← Finset.card_union_of_disjoint hdis, hunion]
  have hsub : Finset.Iic (⟨j, hjn⟩ : Fin n) ⊆ Finset.univ.filter (fun i : Fin n => K i ≤ τ) := by
    intro i hi
    rw [Finset.mem_Iic, Fin.le_def] at hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hK hi).trans hle⟩
  have hcard := Finset.card_le_card hsub
  rw [Fin.card_Iic] at hcard
  dsimp at hcard
  omega
