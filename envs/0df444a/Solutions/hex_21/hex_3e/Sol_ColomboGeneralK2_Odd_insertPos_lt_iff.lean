-- Prove2me | solution 1 for ColomboGeneralK2.Odd.insertPos_lt_iff
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T01:18:21.748932+00:00
-- url     : https://prove2.me/submissions/33f14f5d-ce44-4e11-bcfe-2a67db6054cb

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

theorem solution {n : Nat} [NeZero n] {K : Fin n → ℝ} (hK : Monotone K)
    (τ : ℝ) (i : Fin n) :
    K i < τ ↔ (i : Nat) < insertPos K τ := by
  constructor
  · intro hi
    have hsub : Finset.univ.filter (fun j : Fin n => (j : Nat) ≤ (i : Nat)) ⊆
        Finset.univ.filter (fun j : Fin n => K j < τ) := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_univ _, lt_of_le_of_lt (hK hj.2) hi⟩
    have hcard := Finset.card_le_card hsub
    have hcardL : (Finset.univ.filter (fun j : Fin n => (j : Nat) ≤ (i : Nat))).card = (i : Nat) + 1 := by
      have : Finset.univ.filter (fun j : Fin n => (j : Nat) ≤ (i : Nat)) = Finset.Iic i := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.le_def]
      rw [this, Fin.card_Iic]
    change _ ≤ insertPos K τ at hcard
    omega
  · intro hi
    by_contra hnot
    have hge : τ ≤ K i := le_of_not_gt hnot
    have hsub : Finset.univ.filter (fun j : Fin n => K j < τ) ⊆
        Finset.univ.filter (fun j : Fin n => (j : Nat) < (i : Nat)) := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hji
      exact absurd (hj.2.trans_le hge) (not_lt.mpr (hK (Nat.le_of_not_lt hji)))
    have hcard := Finset.card_le_card hsub
    have hcardR : (Finset.univ.filter (fun j : Fin n => (j : Nat) < (i : Nat))).card = (i : Nat) := by
      have : Finset.univ.filter (fun j : Fin n => (j : Nat) < (i : Nat)) = Finset.Iio i := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def]
      rw [this, Fin.card_Iio]
    change insertPos K τ ≤ _ at hcard
    omega
