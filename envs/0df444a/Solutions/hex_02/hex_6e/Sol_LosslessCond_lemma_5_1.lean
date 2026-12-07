-- Prove2me | solution 1 for LosslessCond.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T21:42:25.310095+00:00
-- url     : https://prove2.me/submissions/cf9c0336-ac21-437d-8c0c-f8a434fe9660

import Mathlib
import Definitions.hex_52.hex_3e.Def_DetCCHard_realRank
import Definitions.hex_5b.hex_eb.Def_LosslessCond_domainFamily
import Definitions.hex_e1.hex_85.Def_LosslessCond_B
import Theorems.hex_17.hex_9e.Thm_LosslessCond_lemma_4_3

set_option autoImplicit false

namespace LC51

open Classical in
theorem pick {Y : Type} [Fintype Y] (μ : Y → ℝ) (hμ0 : ∀ y, 0 ≤ μ y) (hμ1 : ∑ y, μ y = 1)
    (F : Finset (Set Y)) (hF : ∀ A ∈ F, 1 / 2 ≤ ∑ y, A.indicator μ y) :
    ∃ y : Y, (F.card : ℝ) / 2 ≤ ((F.filter (fun A => y ∈ A)).card : ℝ) := by
  have hne : (Finset.univ : Finset Y).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h] at hμ1; simp at hμ1
  obtain ⟨y, -, hy⟩ := Finset.exists_max_image Finset.univ
    (fun y => (F.filter (fun A => y ∈ A)).card) hne
  refine ⟨y, ?_⟩
  have h1 : (F.card : ℝ) / 2 ≤ ∑ A ∈ F, ∑ z, A.indicator μ z := by
    have : ∑ _A ∈ F, (1 / 2 : ℝ) ≤ ∑ A ∈ F, ∑ z, A.indicator μ z := Finset.sum_le_sum hF
    simpa [div_eq_mul_inv] using this
  have h2 : ∑ A ∈ F, ∑ z, A.indicator μ z
      = ∑ z, μ z * ((F.filter (fun A => z ∈ A)).card : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.card_filter]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases hz : z ∈ A
    · simp [hz]
    · simp [hz]
  have h3 : ∑ z, μ z * ((F.filter (fun A => z ∈ A)).card : ℝ)
      ≤ ∑ z, μ z * ((F.filter (fun A => y ∈ A)).card : ℝ) := by
    refine Finset.sum_le_sum fun z _ => ?_
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hy z (Finset.mem_univ z)) (hμ0 z)
  rw [← Finset.sum_mul, hμ1, one_mul] at h3
  linarith

open Classical in
theorem hit {Y : Type} [Fintype Y] (μ : Y → ℝ) (hμ0 : ∀ y, 0 ≤ μ y) (hμ1 : ∑ y, μ y = 1) :
    ∀ (k : ℕ) (F : Finset (Set Y)), F.card ≤ 2 ^ k →
      (∀ A ∈ F, 1 / 2 ≤ ∑ y, A.indicator μ y) →
      ∃ S : Finset Y, S.card ≤ k + 1 ∧ ∀ A ∈ F, ∃ y ∈ S, y ∈ A := by
  intro k
  induction k with
  | zero =>
    intro F hc hF
    obtain ⟨y, hy⟩ := pick μ hμ0 hμ1 F hF
    refine ⟨{y}, by simp, fun A hA => ⟨y, Finset.mem_singleton_self y, ?_⟩⟩
    have h1 : F.card = 1 := by
      have : 0 < F.card := Finset.card_pos.2 ⟨A, hA⟩
      simp at hc; omega
    rw [h1] at hy
    have h2 : 0 < (F.filter (fun A => y ∈ A)).card := by
      have : (0 : ℝ) < ((F.filter (fun A => y ∈ A)).card : ℝ) := by norm_num at hy; linarith
      exact_mod_cast this
    have h3 : F.filter (fun A => y ∈ A) = F := by
      apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      omega
    rw [← h3] at hA
    exact (Finset.mem_filter.1 hA).2
  | succ k ih =>
    intro F hc hF
    obtain ⟨y, hy⟩ := pick μ hμ0 hμ1 F hF
    have hsplit := Finset.card_filter_add_card_filter_not (s := F) (fun A => y ∈ A)
    have hc' : (F.filter (fun A => ¬ y ∈ A)).card ≤ 2 ^ k := by
      have e1 : ((F.filter (fun A => y ∈ A)).card : ℝ) + ((F.filter (fun A => ¬ y ∈ A)).card : ℝ)
          = (F.card : ℝ) := by exact_mod_cast hsplit
      have e2 : (F.card : ℝ) ≤ 2 ^ (k + 1) := by exact_mod_cast hc
      have e3 : ((F.filter (fun A => ¬ y ∈ A)).card : ℝ) ≤ 2 ^ k := by
        rw [pow_succ] at e2; linarith
      exact_mod_cast e3
    obtain ⟨S, hS, hhit⟩ := ih (F.filter (fun A => ¬ y ∈ A)) hc'
      (fun A hA => hF A (Finset.mem_filter.1 hA).1)
    refine ⟨insert y S, ?_, fun A hA => ?_⟩
    · have := Finset.card_insert_le y S; omega
    · by_cases hyA : y ∈ A
      · exact ⟨y, Finset.mem_insert_self y S, hyA⟩
      · obtain ⟨z, hz, hzA⟩ := hhit A (Finset.mem_filter.2 ⟨hA, hyA⟩)
        exact ⟨z, Finset.mem_insert_of_mem hz, hzA⟩

end LC51

open LosslessCond in
open Classical in
theorem solution {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → Bool) (r : ℕ) (hr : 1 ≤ r)
    (hrank : DetCCHard.realRank M ≤ r) (s : ℕ) (μ : Y → ℝ) (hμ0 : ∀ y, 0 ≤ μ y)
    (hμ1 : ∑ y, μ y = 1) :
    ∃ S : Finset Y, S.Nonempty ∧ S.card ≤ a r s ∧
      ∀ G ∈ domainFamily M s, 1 / 2 ≤ ∑ y, (Gᶜ).indicator μ y → ∃ y ∈ S, y ∉ G := by
  have hfin : (domainFamily M s).Finite := Set.toFinite _
  have h43 := lemma_4_3 M r hr hrank s
  have ha : 1 ≤ a r s := by
    unfold a B
    exact Nat.mul_pos (by omega) (by positivity)
  set F : Finset (Set Y) := hfin.toFinset.image (fun G => Gᶜ) with hFdef
  have hFc : F.card ≤ 2 ^ (a r s - 1) := by
    refine le_trans Finset.card_image_le ?_
    rw [← Set.ncard_eq_toFinset_card _ hfin]
    exact h43
  set F' := F.filter (fun A => 1 / 2 ≤ ∑ y, A.indicator μ y) with hF'
  obtain ⟨S, hS, hhit⟩ := LC51.hit μ hμ0 hμ1 (a r s - 1) F'
    (le_trans (Finset.card_filter_le _ _) hFc) (fun A hA => (Finset.mem_filter.1 hA).2)
  have hSc : S.card ≤ a r s := by omega
  have hhit' : ∀ G ∈ domainFamily M s, 1 / 2 ≤ ∑ y, (Gᶜ).indicator μ y → ∃ y ∈ S, y ∉ G := by
    intro G hG hm
    have : Gᶜ ∈ F' := by
      rw [hF', Finset.mem_filter]
      refine ⟨?_, hm⟩
      rw [hFdef, Finset.mem_image]
      exact ⟨G, hfin.mem_toFinset.2 hG, rfl⟩
    obtain ⟨y, hy, hyG⟩ := hhit _ this
    exact ⟨y, hy, hyG⟩
  by_cases hne : S.Nonempty
  · exact ⟨S, hne, hSc, hhit'⟩
  · have hY : Nonempty Y := by
      by_contra h
      rw [not_nonempty_iff] at h
      simp at hμ1
    obtain ⟨y0⟩ := hY
    refine ⟨{y0}, Finset.singleton_nonempty y0, by simpa using ha, fun G hG hm => ?_⟩
    obtain ⟨y, hy, -⟩ := hhit' G hG hm
    exact absurd ⟨y, hy⟩ hne
