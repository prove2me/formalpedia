-- Prove2me | solution 1 for ColomboGeneralK2.Odd.knotAt_eq_iff_between
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T01:47:54.881726+00:00
-- url     : https://prove2.me/submissions/4cb7805b-d793-4653-96dd-2ebae5588ff6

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
    (τ : ℝ) {j : Nat} (hjn : j < n) :
    knotAt K j = τ ↔ insertPos K τ ≤ j ∧ j < insertPos K τ + eqCount K τ := by
  have hdis : Disjoint (Finset.univ.filter (fun i : Fin n => K i < τ))
      (Finset.univ.filter (fun i : Fin n => K i = τ)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have h1 : K i < τ := (Finset.mem_filter.mp hi1).2
    have h2 : K i = τ := (Finset.mem_filter.mp hi2).2
    exact (ne_of_lt h1) h2
  have hunion : Finset.univ.filter (fun i : Fin n => K i < τ) ∪
      Finset.univ.filter (fun i : Fin n => K i = τ) =
      Finset.univ.filter (fun i : Fin n => K i ≤ τ) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro (⟨_, hlt⟩ | ⟨_, heq⟩)
      · exact ⟨Finset.mem_univ _, le_of_lt hlt⟩
      · exact ⟨Finset.mem_univ _, le_of_eq heq⟩
    · intro h
      rcases lt_or_eq_of_le h.2 with hlt | heq
      · exact Or.inl ⟨Finset.mem_univ _, hlt⟩
      · exact Or.inr ⟨Finset.mem_univ _, heq⟩
  have hcardU : (Finset.univ.filter (fun i : Fin n => K i ≤ τ)).card =
      insertPos K τ + eqCount K τ := by
    rw [← hunion]
    exact Finset.card_union_of_disjoint hdis
  constructor
  · intro hj
    have hKj : K ⟨j, hjn⟩ = τ := by
      unfold knotAt at hj
      rwa [dif_pos hjn] at hj
    have hsub1 : Finset.univ.filter (fun i : Fin n => K i < τ) ⊆ Finset.Iio (⟨j, hjn⟩ : Fin n) := by
      intro i hi
      rw [Finset.mem_Iio, Fin.lt_def]
      have hiτ : K i < τ := (Finset.mem_filter.mp hi).2
      by_contra hge
      have hij : (j : Nat) ≤ (i : Nat) := not_lt.mp hge
      have hle : K ⟨j, hjn⟩ ≤ K i := hK hij
      linarith
    have hcard1 := Finset.card_le_card hsub1
    rw [Fin.card_Iio] at hcard1
    have hsub2 : Finset.Iic (⟨j, hjn⟩ : Fin n) ⊆ Finset.univ.filter (fun i : Fin n => K i ≤ τ) := by
      intro i hi
      rw [Finset.mem_Iic, Fin.le_def] at hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (hK hi) (le_of_eq hKj)⟩
    have hcard2 := Finset.card_le_card hsub2
    rw [Fin.card_Iic, hcardU] at hcard2
    exact ⟨hcard1, by dsimp at hcard2; omega⟩
  · rintro ⟨h1, h2⟩
    unfold knotAt
    rw [dif_pos hjn]
    rcases lt_trichotomy (K ⟨j, hjn⟩) τ with hlt | heq | hgt
    · exfalso
      have hsub : Finset.Iic (⟨j, hjn⟩ : Fin n) ⊆ Finset.univ.filter (fun i : Fin n => K i < τ) := by
        intro i hi
        rw [Finset.mem_Iic, Fin.le_def] at hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt (hK hi) hlt⟩
      have hcard := Finset.card_le_card hsub
      rw [Fin.card_Iic] at hcard
      change _ ≤ insertPos K τ at hcard
      dsimp at hcard
      omega
    · exact heq
    · exfalso
      have hsub : Finset.univ.filter (fun i : Fin n => K i ≤ τ) ⊆ Finset.Iio (⟨j, hjn⟩ : Fin n) := by
        intro i hi
        rw [Finset.mem_Iio, Fin.lt_def]
        have hiτ : K i ≤ τ := (Finset.mem_filter.mp hi).2
        by_contra hge
        have hij : (j : Nat) ≤ (i : Nat) := not_lt.mp hge
        have hle : K ⟨j, hjn⟩ ≤ K i := hK hij
        linarith
      have hcard := Finset.card_le_card hsub
      rw [Fin.card_Iio, hcardU] at hcard
      dsimp at hcard
      omega
