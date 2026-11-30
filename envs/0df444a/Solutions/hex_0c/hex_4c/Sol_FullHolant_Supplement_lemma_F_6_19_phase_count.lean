-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_19_phase_count
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:22:28.866352+00:00
-- url     : https://prove2.me/submissions/2a64ad3d-3bf0-4691-9645-beb932cab863

import Mathlib

set_option autoImplicit false

open Finset

theorem solution {Y : Type} [Fintype Y] [DecidableEq Y] (A B : Y → ℂ) (Φ : Finset ℂ)
    (hsupp : ∀ s ∈ Φ, (univ.filter (fun y => A y - s * B y ≠ 0)).card ≤ 4) :
    (Φ.card - 1) * (univ.filter (fun y => A y ≠ 0 ∨ B y ≠ 0)).card ≤ 4 * Φ.card ∧
    ∀ c : Y → Y, (∀ y, c (c y) = y) → (∀ y, c y ≠ y) →
      (∀ y, (A y ≠ 0 ∨ B y ≠ 0) → (A (c y) ≠ 0 ∨ B (c y) ≠ 0)) → 5 ≤ Φ.card →
      (univ.filter (fun y => A y ≠ 0 ∨ B y ≠ 0)).card ≤ 4 := by
  classical
  set U := univ.filter (fun y => A y ≠ 0 ∨ B y ≠ 0) with hU
  -- a nonzero coordinate vanishes at most at one phase
  have key : ∀ y, (A y ≠ 0 ∨ B y ≠ 0) →
      Φ.card - 1 ≤ (Φ.filter (fun s => A y - s * B y ≠ 0)).card := by
    intro y hy
    have h1 : (Φ.filter (fun s => A y - s * B y = 0)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro s hs t ht
      simp only [mem_filter] at hs ht
      by_contra hne
      have hB : B y = 0 := by
        have : (s - t) * B y = 0 := by linear_combination ht.2 - hs.2
        rcases mul_eq_zero.mp this with h | h
        · exact absurd (sub_eq_zero.mp h) hne
        · exact h
      have hA : A y = 0 := by have := hs.2; rw [hB, mul_zero, sub_zero] at this; exact this
      rcases hy with h | h
      · exact h hA
      · exact h hB
    have h2 := Finset.card_filter_add_card_filter_not
      (s := Φ) (fun s => A y - s * B y = 0)
    simp only [ne_eq] at h2 ⊢
    omega
  -- double counting
  have hdc : (∑ s ∈ Φ, (univ.filter (fun y => A y - s * B y ≠ 0)).card) =
      ∑ y : Y, (Φ.filter (fun s => A y - s * B y ≠ 0)).card := by
    simp only [card_eq_sum_ones, sum_filter]
    exact sum_comm
  have hmain : (Φ.card - 1) * U.card ≤ 4 * Φ.card := by
    calc (Φ.card - 1) * U.card = ∑ y ∈ U, (Φ.card - 1) := by
            rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ y ∈ U, (Φ.filter (fun s => A y - s * B y ≠ 0)).card :=
            sum_le_sum (fun y hy => key y (by simpa [hU] using hy))
      _ ≤ ∑ y : Y, (Φ.filter (fun s => A y - s * B y ≠ 0)).card :=
            sum_le_sum_of_subset (subset_univ _)
      _ = ∑ s ∈ Φ, (univ.filter (fun y => A y - s * B y ≠ 0)).card := hdc.symm
      _ ≤ ∑ s ∈ Φ, 4 := sum_le_sum hsupp
      _ = 4 * Φ.card := by rw [sum_const, smul_eq_mul, mul_comm]
  refine ⟨hmain, ?_⟩
  intro c hc hfix hclosed hΦ
  -- a set closed under a fixed-point-free involution has even cardinality
  have heven : ∀ n, ∀ S : Finset Y, S.card = n → (∀ y ∈ S, c y ∈ S) → Even S.card := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro S hS hcl
      rcases S.eq_empty_or_nonempty with h | ⟨y, hy⟩
      · simp [h]
      · have hcy : c y ∈ S.erase y := mem_erase.mpr ⟨hfix y, hcl y hy⟩
        have hcard : ((S.erase y).erase (c y)).card + 2 = S.card := by
          rw [card_erase_of_mem hcy, card_erase_of_mem hy]
          have : 1 ≤ S.card := card_pos.mpr ⟨y, hy⟩
          have : 1 ≤ (S.erase y).card := card_pos.mpr ⟨c y, hcy⟩
          rw [card_erase_of_mem hy] at this
          omega
        have hcl' : ∀ z ∈ (S.erase y).erase (c y), c z ∈ (S.erase y).erase (c y) := by
          intro z hz
          simp only [mem_erase] at hz ⊢
          obtain ⟨hzcy, hzy, hzS⟩ := hz
          refine ⟨?_, ?_, hcl z hzS⟩
          · intro h; apply hzy; rw [← hc z, h, hc y]
          · intro h; apply hzcy; rw [← h, hc z]
        have := ih _ (by omega) _ rfl hcl'
        rw [← hcard]
        exact this.add even_two
  have hUe : Even U.card := heven _ U rfl (fun y hy => by
    simp only [hU, mem_filter, mem_univ, true_and] at hy ⊢
    exact hclosed y hy)
  -- (N - 1)|U| ≤ 4N with N ≥ 5 gives |U| ≤ 5
  have h5 : U.card ≤ 5 := by
    by_contra h
    push_neg at h
    have : (Φ.card - 1) * 6 ≤ (Φ.card - 1) * U.card := Nat.mul_le_mul_left _ h
    omega
  obtain ⟨k, hk⟩ := hUe
  omega
