-- Prove2me | solution 1 for DeliberationMatching.corollary_4_2
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:17:14.963957+00:00
-- url     : https://prove2.me/submissions/4db3a627-1bab-4e59-bdf4-388026269b59

import Mathlib
import Definitions.hex_52.hex_c5.Def_DeliberationMatching_Protocol

set_option autoImplicit false

open DeliberationMatching

open PctDistortion

set_option maxHeartbeats 800000 in
private theorem pairwiseBound {V C : Type} [Fintype V] [Nonempty V] [Fintype C]
    (E : Election V C) (D : V ⊕ C → V ⊕ C → ℝ) (hD : IsPseudometric D) (hcons : Consistent E D)
    (out : V → V → C → C → Prop) (hout : IsDeliberationOutcome D out)
    (Mt : C → C → Finset (V × V)) (hMt : IsMatchingSystem E Mt)
    (A B : C) (hAB : A ≠ B) (hwin : 1 / 2 ≤ protocolWeight E out Mt 1 A B) :
    socialCost D A ≤ 2 * socialCost D B := by
  classical
  let S := prefSet E A B
  let T := prefSet E B A
  let L := (Mt A B).filter (fun p => out p.1 p.2 A B)
  obtain ⟨⟨hm, hi, hj, hcard⟩, hswap⟩ := hMt A B hAB
  change (Mt A B).card = min S.card T.card at hcard
  have hcount : L.card + matchWins out Mt B A = (Mt A B).card := by
    unfold matchWins
    rw [hswap, Finset.filter_image, Finset.card_image_of_injective _ Prod.swap_injective]
    have hflip (p : V × V) : out p.swap.1 p.swap.2 B A ↔ ¬out p.1 p.2 A B :=
      (hout.1 p.2 p.1 B A).trans (hout.2.1 p.1 p.2 B A hAB.symm)
    simp only [hflip]
    exact Finset.card_filter_add_card_filter_not (s := Mt A B) (fun p => out p.1 p.2 A B)
  have hscore : T.card + matchWins out Mt B A ≤ S.card + L.card := by
    unfold protocolWeight at hwin
    have hp : 0 < score E out Mt 1 A B + score E out Mt 1 B A := by
      apply lt_of_le_of_ne (by unfold score; positivity)
      intro he
      rw [← he, div_zero] at hwin
      norm_num at hwin
    rw [le_div_iff₀ hp] at hwin
    have h : score E out Mt 1 B A ≤ score E out Mt 1 A B := by linarith
    simp only [score, one_mul, div_le_div_iff_of_pos_right
      (show (0:ℝ) < Fintype.card V by positivity)] at h
    change (T.card : ℝ) + matchWins out Mt B A ≤ (S.card : ℝ) + L.card at h
    exact_mod_cast h
  have hsize : 2 * T.card ≤ S.card + 3 * L.card := by
    have hw : L.card ≤ (Mt A B).card := Finset.card_filter_le _ _
    omega
  let d := D (.inr A) (.inr B)
  have hd : 0 ≤ d := by
    unfold d
    linarith only [hD.1 (.inr A), hD.2.1 (.inr A) (.inr B), hD.2.2 (.inr A) (.inr B) (.inr A)]
  have htri (v : V) : d ≤ vcDist D v A + vcDist D v B := by
    unfold d vcDist
    rw [← hD.2.1 (.inr A) (.inl v)]
    exact hD.2.2 _ _ _
  let g := fun v => vcDist D v A - 2 * vcDist D v B
  have hS (i) (hi : i ∈ S) : g i ≤ -(d / 2) := by
    have := hcons i A B (Finset.mem_filter.mp hi).2
    unfold g
    linarith only [this, htri i]
  have hT (i) : g i ≤ d := by
    unfold g d vcDist
    linarith only [hD.2.2 (.inl i) (.inr B) (.inr A), hD.2.1 (.inr A) (.inr B),
      hD.1 (.inl i), hD.2.2 (.inl i) (.inr B) (.inl i), hD.2.1 (.inl i) (.inr B)]
  have hL (p : V × V) (hp : p ∈ L) : g p.1 + g p.2 ≤ -d := by
    have hh := (hout.2.1 p.1 p.2 A B hAB).mp (Finset.mem_filter.mp hp).2
    have h := le_of_not_gt (mt (hout.2.2 p.1 p.2 B A) hh)
    unfold g
    linarith only [h, htri p.1, htri p.2]
  have deficit (f : V × V → V) (U : Finset V) (b : ℝ) (hb : ∀ i ∈ U, g i ≤ b)
      (hs : ∀ p ∈ L, f p ∈ U) (hin : Set.InjOn f L) :
      ∑ p ∈ L, (b - g (f p)) ≤ U.card * b - ∑ i ∈ U, g i := by
    have sub : L.image f ⊆ U := Finset.image_subset_iff.mpr hs
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => b - g i) sub
      (fun i hi _ => sub_nonneg.mpr (hb i hi))
    rw [Finset.sum_image hin, Finset.sum_sub_distrib (s := U), Finset.sum_const, nsmul_eq_mul] at h
    exact h
  have hs := deficit Prod.fst S (-(d / 2)) hS
    (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hm p (Finset.mem_filter.mp hp).1).2.2.1⟩)
    (fun p hp q hq => hi p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1)
  have ht := deficit Prod.snd T d (fun i _ => hT i)
    (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hm p (Finset.mem_filter.mp hp).1).2.2.2⟩)
    (fun p hp q hq => hj p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1)
  have gain : L.card * (3 * d / 2) ≤
      (∑ p ∈ L, (-(d / 2) - g p.1)) + ∑ p ∈ L, (d - g p.2) := by
    rw [← Finset.sum_add_distrib, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun p hp => by linarith only [hL p hp]
  have hpart : (∑ i ∈ S, g i) + (∑ i ∈ T, g i) = ∑ i, g i := by
    have he : T = Finset.univ.filter (fun i => ¬E.prefers i A B) := by
      apply Finset.filter_congr
      intro i _
      have : IsStrictTotalOrder C (E.prefers i) := E.isStrictTotalOrder i
      exact ⟨fun h => asymm h, fun h => ((trichotomous_of (E.prefers i) A B).resolve_left h).resolve_left hAB⟩
    rw [he]
    exact Finset.sum_filter_add_sum_filter_not _ (fun i => E.prefers i A B) g
  have hc : (2:ℝ) * T.card ≤ S.card + 3 * (L.card : ℝ) := by exact_mod_cast hsize
  have hfinal : ∑ i, g i ≤ 0 := by
    linarith only [hs, ht, gain, hpart, mul_le_mul_of_nonneg_right hc hd]
  unfold g at hfinal
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hfinal
  exact sub_nonpos.mp hfinal

theorem solution {V C : Type} [Fintype V] [Nonempty V] [Fintype C]
    (E : Election V C) (D : V ⊕ C → V ⊕ C → ℝ) (hD : IsPseudometric D) (hcons : Consistent E D)
    (out : V → V → C → C → Prop) (hout : IsDeliberationOutcome D out)
    (Mt : C → C → Finset (V × V)) (hMt : IsMatchingSystem E Mt)
    (A : C) (hA : A ∈ protocolWinners E out Mt (1 / 2) 1) (B : C) :
    socialCost D A ≤ 4 * socialCost D B := by
  have hp : 0 ≤ socialCost D B := by
    apply Finset.sum_nonneg
    intro v _
    unfold vcDist
    linarith only [hD.1 (.inl v), hD.2.1 (.inl v) (.inr B), hD.2.2 (.inl v) (.inr B) (.inl v)]
  have bound := pairwiseBound E D hD hcons out hout Mt hMt
  by_cases h : B = A
  · subst A; linarith
  rcases hA B h with hab | ⟨c, hca, hcb, hac, hcb'⟩
  · have := bound A B (Ne.symm h) (by linarith)
    linarith
  · linarith [bound A c hca.symm (by linarith), bound c B hcb hcb']
