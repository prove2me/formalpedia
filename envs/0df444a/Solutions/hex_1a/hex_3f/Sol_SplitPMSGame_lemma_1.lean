-- Prove2me | solution 1 for SplitPMSGame.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T17:36:03.092548+00:00
-- url     : https://prove2.me/submissions/6c4648c8-5645-49a6-b487-233b625108c3

import Mathlib
import Definitions.hex_3b.hex_0a.Def_SplitPMSGame_pmsCost
import Definitions.hex_6a.hex_db.Def_SplitPMSGame_marginalInc

namespace SplitPMSGame

lemma sorted_weighted_sum (l : List ℝ) (hl : l.Pairwise (· ≤ ·)) :
    2 * ∑ k ∈ Finset.range l.length, ((l.length - k : ℕ) : ℝ) * l.getD k 0 =
      (l.map (fun x => (l.map (fun y => min x y)).sum)).sum + l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.pairwise_cons] at hl
    have h1 : ∀ y ∈ t, min a y = a := fun y hy => min_eq_left (hl.1 y hy)
    have h2 : ∀ x ∈ t, min x a = a := fun x hx => min_eq_right (hl.1 x hx)
    have e1 : (t.map (fun y => min a y)).sum = t.length * a := by
      rw [List.map_congr_left h1]; simp
    have e2 : (t.map (fun x => min x a + (t.map (fun y => min x y)).sum)).sum =
        t.length * a + (t.map (fun x => (t.map (fun y => min x y)).sum)).sum := by
      rw [List.sum_map_add, List.map_congr_left h2]; simp
    have ih' := ih hl.2
    simp only [List.length_cons, List.map_cons, List.sum_cons, min_self]
    rw [e1, e2, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.sub_zero]
    have : ∀ k ∈ Finset.range t.length,
        ((t.length + 1 - (k + 1) : ℕ) : ℝ) * t.getD k 0 = ((t.length - k : ℕ) : ℝ) * t.getD k 0 := by
      intro k _; congr 2; omega
    rw [Finset.sum_congr rfl this]
    push_cast
    linarith

lemma tele {ψ : ℕ} (p : Fin ψ → ℝ) (c : Fin ψ) :
    ∑ j : Fin ψ, marginalInc p j * (if j ≤ c then 1 else 0) = p c := by
  obtain ⟨n, hn⟩ := c
  induction n with
  | zero =>
    rw [Finset.sum_eq_single ⟨0, hn⟩]
    · simp [marginalInc]
    · intro b _ hb
      have : ¬ b ≤ ⟨0, hn⟩ := by
        intro h; apply hb; ext; simp [Fin.le_def] at h; simp [h]
      simp [this]
    · simp
  | succ n ih =>
    have key : ∀ j : Fin ψ, marginalInc p j * (if j ≤ ⟨n + 1, hn⟩ then 1 else 0) =
        marginalInc p j * (if j ≤ ⟨n, by omega⟩ then 1 else 0) +
          (if j = ⟨n + 1, hn⟩ then marginalInc p j else 0) := by
      intro j
      rcases lt_trichotomy (j : ℕ) (n + 1) with h | h | h
      · have a1 : j ≤ ⟨n + 1, hn⟩ := by rw [Fin.le_def]; simp; omega
        have a2 : j ≤ ⟨n, by omega⟩ := by rw [Fin.le_def]; simp; omega
        have a3 : j ≠ ⟨n + 1, hn⟩ := by intro e; rw [e] at h; simp at h
        simp [a1, a2, a3]
      · have a1 : j = ⟨n + 1, hn⟩ := Fin.ext h
        subst a1
        have a2 : ¬ (⟨n + 1, hn⟩ : Fin ψ) ≤ ⟨n, by omega⟩ := by rw [Fin.le_def]; simp
        simp [a2]
      · have a1 : ¬ j ≤ ⟨n + 1, hn⟩ := by rw [Fin.le_def]; simp; omega
        have a2 : ¬ j ≤ ⟨n, by omega⟩ := by rw [Fin.le_def]; simp; omega
        have a3 : j ≠ ⟨n + 1, hn⟩ := by intro e; rw [e] at h; simp at h
        simp [a1, a2, a3]
    rw [Finset.sum_congr rfl (fun j _ => key j), Finset.sum_add_distrib, ih (by omega)]
    simp [marginalInc]

end SplitPMSGame

open SplitPMSGame in
theorem solution {N : Type*} [Fintype N] [DecidableEq N] {ψ : ℕ} (p : Fin ψ → ℝ)
    (f : Fin ψ → N) (v : N → ℚ) (hv : ∀ i, 0 < v i) (hp : ∀ j, 0 ≤ p j) (hmono : Monotone p)
    (hf : Function.Surjective f) :
    (∀ j, 0 ≤ SplitPMSGame.marginalInc p j) ∧
      ∀ S : Finset N, SplitPMSGame.pmsCost p f v S =
        ∑ j : Fin ψ, SplitPMSGame.marginalInc p j *
          (((SplitPMSGame.countFrom f S j : ℝ) * ((SplitPMSGame.countFrom f S j : ℝ) + 1)) /
            (2 * SplitPMSGame.speed v S)) := by
  refine ⟨fun j => ?_, fun S => ?_⟩
  · unfold marginalInc
    split_ifs with h
    · simpa using hp j
    · have : (⟨(j : ℕ) - 1, by omega⟩ : Fin ψ) ≤ j := by rw [Fin.le_def]; simp
      linarith [hmono this]
  · set J := jobsOf f S
    set V := speed v S
    set q : Multiset ℝ := J.val.map p
    have hs := sorted_weighted_sum (q.sort) (Multiset.pairwise_sort q (· ≤ ·))
    have hcard : (q.sort).length = q.card := by simp
    have hX : ((q.sort).map (fun x => ((q.sort).map (fun y => min x y)).sum)).sum =
        ∑ a ∈ J, ∑ b ∈ J, min (p a) (p b) := by
      have inner : ∀ x, ((q.sort).map (fun y => min x y)).sum = (q.map (fun y => min x y)).sum := by
        intro x; rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.sort_eq]
      simp only [inner]
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.sort_eq]
      simp only [q, Multiset.map_map, Function.comp_def]
      rfl
    have hY : (q.sort).sum = ∑ a ∈ J, p a := by
      rw [← Multiset.sum_coe, Multiset.sort_eq]; rfl
    rw [hcard, hX, hY] at hs
    have hK : ∀ j : Fin ψ, (countFrom f S j : ℝ) = ∑ a ∈ J, (if j ≤ a then (1 : ℝ) else 0) := by
      intro j; simp [countFrom, J, Finset.sum_boole]
    have hmain : ∑ j : Fin ψ, marginalInc p j *
        ((countFrom f S j : ℝ) * ((countFrom f S j : ℝ) + 1)) =
        ∑ a ∈ J, ∑ b ∈ J, min (p a) (p b) + ∑ a ∈ J, p a := by
      have e : ∀ j : Fin ψ, marginalInc p j * ((countFrom f S j : ℝ) * ((countFrom f S j : ℝ) + 1)) =
          ∑ a ∈ J, ∑ b ∈ J, marginalInc p j * (if j ≤ min a b then 1 else 0) +
            ∑ a ∈ J, marginalInc p j * (if j ≤ a then 1 else 0) := by
        intro j
        rw [hK, mul_add, mul_one, Finset.sum_mul, mul_add]
        congr 1
        · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
          rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _
          by_cases ha : j ≤ a <;> by_cases hb : j ≤ b <;> simp [ha, hb]
        · rw [Finset.mul_sum]
      rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_add_distrib, Finset.sum_comm,
        Finset.sum_comm (s := Finset.univ) (t := J)]
      congr 1
      · apply Finset.sum_congr rfl; intro a _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro b _
        rw [tele, hmono.map_min]
      · apply Finset.sum_congr rfl; intro a _; rw [tele]
    unfold pmsCost sptCost
    rw [show (J.val.map p).card = J.card from by simp] at hs ⊢
    simp_rw [mul_div_assoc']
    rw [← Finset.sum_div, hmain, ← hs]
    simp only [q] at *
    field_simp
    rfl
