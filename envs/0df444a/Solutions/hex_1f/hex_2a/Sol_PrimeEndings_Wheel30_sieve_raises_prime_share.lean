-- Prove2me | solution 1 for PrimeEndings.Wheel30.sieve_raises_prime_share
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T09:53:30.888507+00:00
-- url     : https://prove2.me/submissions/bd9835b4-3692-4ac7-b8cc-f08f0842ae9b

import Definitions.hex_2e.hex_5a.Def_PrimeEndings_Wheel30
import Mathlib

open PrimeEndings.Wheel30

theorem aux_prime_survives (p : ℕ) (hp : p.Prime) (h5 : 5 < p) : survives p := by
  have h2 : ¬ 2 ∣ p := fun h ↦ by have := hp.eq_one_or_self_of_dvd 2 h; omega
  have h3 : ¬ 3 ∣ p := fun h ↦ by have := hp.eq_one_or_self_of_dvd 3 h; omega
  have h5' : ¬ 5 ∣ p := fun h ↦ by have := hp.eq_one_or_self_of_dvd 5 h; omega
  unfold survives
  omega

theorem aux_survivors_count (m : ℕ) : Nat.count survives (30 * m) = 8 * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 30 * (m + 1) = 30 * m + 30 by ring, Nat.count_add, ih]
    have h8 : Nat.count (fun k ↦ survives (30 * m + k)) 30 = 8 := by
      rw [Nat.count_eq_card_filter_range,
        Finset.filter_congr (q := survives) (fun k _ ↦ by unfold survives; omega)]
      decide
    rw [h8]
    ring

theorem aux_removed_primes_subset (n : ℕ) :
    (Finset.range n).filter (fun x ↦ x.Prime ∧ ¬ survives x) ⊆ {2, 3, 5} := by
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_range] at hx
  obtain ⟨-, hp, hs⟩ := hx
  have hx5 : x ≤ 5 := by
    by_contra h
    exact hs (aux_prime_survives x hp (by omega))
  interval_cases x <;> simp_all <;> norm_num at hp

theorem aux_primes_le (n : ℕ) :
    Nat.count Nat.Prime n ≤ Nat.count (fun x ↦ x.Prime ∧ survives x) n + 3 := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  have hsplit : (Finset.range n).filter Nat.Prime ⊆
      (Finset.range n).filter (fun x ↦ x.Prime ∧ survives x) ∪
        (Finset.range n).filter (fun x ↦ x.Prime ∧ ¬ survives x) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_union] at hx ⊢
    by_cases h : survives x
    · exact Or.inl ⟨hx.1, hx.2, h⟩
    · exact Or.inr ⟨hx.1, hx.2, h⟩
  have h3 : ((Finset.range n).filter (fun x ↦ x.Prime ∧ ¬ survives x)).card ≤ 3 :=
    (Finset.card_le_card (aux_removed_primes_subset n)).trans (by decide)
  calc ((Finset.range n).filter Nat.Prime).card
      ≤ _ := Finset.card_le_card hsplit
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := by omega

theorem solution (m : ℕ) (hm : 1 ≤ m) :
    (Nat.count Nat.Prime (30 * m) : ℚ) / (30 * m) <
      (Nat.count (fun x ↦ x.Prime ∧ survives x) (30 * m) : ℚ) /
        (Nat.count survives (30 * m)) := by
  set P := Nat.count Nat.Prime (30 * m)
  set Q := Nat.count (fun x ↦ x.Prime ∧ survives x) (30 * m)
  have hQ : P ≤ Q + 3 := aux_primes_le (30 * m)
  have hP : 10 ≤ P := by
    have h30 : Nat.count Nat.Prime 30 = 10 := by decide
    have := Nat.count_monotone Nat.Prime (show 30 ≤ 30 * m by omega)
    omega
  rw [aux_survivors_count, div_lt_div_iff₀ (by positivity) (by positivity)]
  have key : (P : ℚ) * (8 * m) < Q * (30 * m) := by
    have hm' : (0 : ℚ) < m := by exact_mod_cast hm
    have hQ' : (P : ℚ) ≤ Q + 3 := by exact_mod_cast hQ
    have hP' : (10 : ℚ) ≤ P := by exact_mod_cast hP
    nlinarith
  push_cast
  linarith
