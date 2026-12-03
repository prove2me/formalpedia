-- Prove2me | solution 1 for PctDistortion.lemma_10
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T22:12:08.585291+00:00
-- url     : https://prove2.me/submissions/95af7c00-3dd2-4a54-a179-d4213e692b31

import Mathlib
import Definitions.hex_12.hex_27.Def_PctDistortion_Election
import Definitions.hex_fa.hex_c4.Def_PctDistortion_IsMetric
import Definitions.hex_4f.hex_8d.Def_PctDistortion_percentileCost
import Definitions.hex_6c.hex_13.Def_PctDistortion_alphaMajority

open PctDistortion

theorem solution (α : ℝ) (hα₁ : 1 / 2 ≤ α) (hα₂ : α < 1) {V C : Type} [Fintype V] [Nonempty V]
    [Fintype C] [Nonempty C] (E : Election V C) (d : V → C → ℝ) (hd : IsMetric d)
    (hcons : Consistent E d) (i j : C) (hji : ¬ (alphaMajority α E).Adj j i) :
    percentileCost α d i ≤ 3 * percentileCost α d j := by
  classical
  set n := Fintype.card V with hn
  set k := ⌊α * (n : ℝ) + 1⌋₊ with hk
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Fintype.card_pos
  -- k ≤ n and 2k > n
  have hk_le : k ≤ n := by
    have : α * (n : ℝ) + 1 < (n : ℝ) + 1 := by nlinarith
    have h := Nat.floor_lt (by nlinarith : (0:ℝ) ≤ α * n + 1) |>.mpr (by exact_mod_cast this)
    omega
  have hk2 : n < 2 * k := by
    have h1 : α * (n : ℝ) + 1 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have : (n : ℝ) < 2 * (k : ℝ) := by nlinarith
    exact_mod_cast this
  -- attainment of percentileCost α d j
  set S := {t : ℝ | ∃ v, d v j = t ∧ k ≤ (Finset.univ.filter (fun w => d w j ≤ t)).card} with hS
  have hSfin : S.Finite := (Set.finite_range (fun v => d v j)).subset (by
    rintro t ⟨v, rfl, -⟩; exact ⟨v, rfl⟩)
  have hSne : S.Nonempty := by
    obtain ⟨v0, -, hv0⟩ := Finset.exists_max_image Finset.univ (fun v => d v j) Finset.univ_nonempty
    refine ⟨d v0 j, v0, rfl, ?_⟩
    rw [Finset.filter_true_of_mem (fun w _ => hv0 w (Finset.mem_univ w))]
    simpa [hn] using hk_le
  have hmem : percentileCost α d j ∈ S := hSne.csInf_mem hSfin
  obtain ⟨-, -, hB⟩ := hmem
  set cj := percentileCost α d j
  set B := Finset.univ.filter (fun w => d w j ≤ cj)
  set A := Finset.univ.filter (fun v => ¬ E.prefers v j i)
  have hAc : (Finset.univ.filter (fun v => E.prefers v j i)).card < k := by
    simpa [alphaMajority, hk] using hji
  have hA : n < A.card + k := by
    have h : (Finset.univ.filter (fun v => E.prefers v j i)).card + A.card = n :=
      Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun v => E.prefers v j i)
    omega
  -- some v* in A ∩ B
  have hinter : (A ∩ B).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hdisj : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr h
    have := Finset.card_union_of_disjoint hdisj
    have := Finset.card_le_univ (A ∪ B)
    omega
  obtain ⟨vs, hvs⟩ := hinter
  rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hvs
  obtain ⟨⟨-, hvsA⟩, -, hvsB⟩ := hvs
  have hvs_ij : d vs i ≤ d vs j := by
    by_cases hij : i = j
    · subst hij; exact le_rfl
    · have := (E.isStrictTotalOrder vs).trichotomous i j
      by_cases h : E.prefers vs i j
      · exact hcons vs i j h
      · exact absurd (this h hvsA) hij
  -- every w ∈ B has d w i ≤ 3 cj
  have hBi : ∀ w ∈ B, d w i ≤ 3 * cj := by
    intro w hw
    rw [Finset.mem_filter] at hw
    have := hd.2 w vs i j
    linarith [hw.2]
  have hBne : B.Nonempty := Finset.card_pos.mp (by
    have : 1 ≤ k := by rw [hk]; exact Nat.le_floor (by push_cast; nlinarith)
    omega)
  obtain ⟨w0, hw0B, hw0⟩ := Finset.exists_max_image B (fun w => d w i) hBne
  have hin : d w0 i ∈ {t : ℝ | ∃ v, d v i = t ∧
      k ≤ (Finset.univ.filter (fun w => d w i ≤ t)).card} := by
    refine ⟨w0, rfl, le_trans hB (Finset.card_le_card ?_)⟩
    intro w hw
    rw [Finset.mem_filter] at hw ⊢
    exact ⟨Finset.mem_univ _, hw0 w (Finset.mem_filter.mpr hw)⟩
  have hbdd : BddBelow {t : ℝ | ∃ v, d v i = t ∧
      k ≤ (Finset.univ.filter (fun w => d w i ≤ t)).card} :=
    ⟨0, by rintro t ⟨v, rfl, -⟩; exact hd.1 v i⟩
  calc percentileCost α d i ≤ d w0 i := csInf_le hbdd hin
    _ ≤ 3 * cj := hBi w0 hw0B
