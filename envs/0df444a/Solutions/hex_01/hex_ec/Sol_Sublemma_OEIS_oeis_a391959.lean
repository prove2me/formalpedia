-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a391959
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T13:07:36.993695+00:00
-- url     : https://prove2.me/submissions/8d87b30c-3219-4e8c-9ff2-992fb99971c5

import Mathlib
import Definitions.hex_97.hex_e2.Def_Sublemma_Rem_oeis_a391959

set_option autoImplicit false

open Problem

open Problem Finset

noncomputable def v (k : ℕ) : ℤ := padicValNat 3 k
noncomputable def S (N : ℕ) := ∑ k ∈ range N, v (k + 1)
noncomputable def A (N : ℕ) := ∑ k ∈ range N, (4 * (k + 1 : ℤ) - 2 * N - 1) * v (k + 1)

theorem O (N : ℕ) : A (N + 1) = A N - 2 * S N + (2 * N + 1) * v (N + 1) ∧ S (N + 1) = S N + v (N + 1) := by
  refine ⟨?_, sum_range_succ ..⟩
  rw [A, A, S, sum_range_succ, mul_sum, ← sum_sub_distrib]
  push_cast
  congr 1
  · exact sum_congr rfl fun _ _ => by ring
  · ring

theorem L (N t : ℕ) (h : ∀ s < t, v (N + s + 1) = v (s + 1)) :
    A (N + t) = A N + A t - 2 * t * S N + 2 * N * S t ∧ S (N + t) = S N + S t := by
  induction t with
  | zero => simp [A, S]
  | succ t ih =>
    obtain ⟨h1, h2⟩ := ih fun s hs => h s (by omega)
    rw [← add_assoc, (O (N + t)).1, (O (N + t)).2, (O t).1, (O t).2, h1, h2, h t (by omega)]
    constructor <;> push_cast <;> ring

theorem V (m N t : ℕ) (hd : 3 ^ m ∣ N) (h1 : 0 < t) (h2 : t < 3 ^ m) : v (N + t) = v t := by
  unfold v; congr 1; refine eq_of_forall_le_iff fun k => ?_
  rw [← padicValNat_dvd_iff_le (by omega), ← padicValNat_dvd_iff_le (by omega)]
  rcases le_total k m with h | h
  · exact Nat.dvd_add_right ((pow_dvd_pow 3 h).trans hd)
  · have := Nat.pow_le_pow_right (by norm_num : 0 < 3) h
    exact iff_of_false (fun hh => by
      have := Nat.le_of_dvd h1 ((Nat.dvd_add_right hd).1 ((pow_dvd_pow 3 h).trans hh)); omega)
      fun hh => by have := Nat.le_of_dvd h1 hh; omega

theorem B (m Q : ℕ) (hQ : 3 ^ m = Q + 1) (n : ℕ) :
    A ((Q + 1) * n) = n * A (Q + 1) + (Q + 1) * A n + Q * S n ∧ S ((Q + 1) * n) = n * S (Q + 1) + S n := by
  induction n with
  | zero => simp [A, S]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := L ((Q + 1) * n) Q fun s hs => V m _ (s + 1) (by simp [hQ]) (by omega) (by rw [hQ]; omega)
    have e : v ((Q + 1) * n + Q + 1) = v (n + 1) + m := by
      rw [show (Q + 1) * n + Q + 1 = (n + 1) * 3 ^ m by rw [hQ]; ring, v, v,
        padicValNat.mul (by omega) (by positivity), padicValNat.prime_pow, Nat.cast_add]
    have f : v (Q + 1) = m := by rw [← hQ]; simp [v]
    rw [show (Q + 1) * (n + 1) = (Q + 1) * n + Q + 1 by ring, (O ((Q + 1) * n + Q)).1, (O ((Q + 1) * n + Q)).2, (O n).1, (O n).2, h1, h2, ih.1,
      ih.2, (O Q).1, (O Q).2, e, f]
    constructor <;> push_cast <;> ring

theorem P (f : ℕ → ℤ) (n : ℕ) :
    padicValRat 3 (∏ k ∈ Icc 1 n, (k : ℚ) ^ f k) = ∑ k ∈ range n, f (k + 1) * v (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_Icc_succ_top (by omega), sum_range_succ, ← ih, padicValRat.mul (prod_ne_zero_iff.2 fun a h => zpow_ne_zero _ (by
      simp at h; norm_cast; omega)) (by positivity), padicValRat.zpow, padicValRat.of_nat]; rfl

theorem solution :
    a 1 = 0 ∧
    (∀ n : ℕ, 1 ≤ n → a (3 ^ n) = 3 * a (3 ^ (n - 1)) + 2 * 3 ^ n - 1) ∧
    (∀ n m k : ℕ, 1 ≤ m → 0 < k → k < 3 →
      a (n * 3 ^ m + 3 ^ (m - 1) * k) =
        a (n * 3 ^ m) + k * a (3 ^ (m - 1)) -
          2 * k * 3 ^ (m - 1) * ∑ i ∈ Finset.Icc 1 n, (A051064 i : ℤ)) := by
  have a_eq n : a n = A n := by
    rw [a, A391956, P, A]; exact sum_congr rfl fun k _ => by push_cast; ring
  have z n : v (3 * n + 1) = 0 ∧ v (3 * n + 1 + 1) = 0 :=
    ⟨by simp [v, padicValNat.eq_zero_of_not_dvd (show ¬ 3 ∣ 3 * n + 1 by omega)],
     by simp [v, padicValNat.eq_zero_of_not_dvd (show ¬ 3 ∣ 3 * n + 1 + 1 by omega)]⟩
  have h3 : A 3 = 5 ∧ S 3 = 1 := by
    norm_num [A, S, v, sum_range_succ, padicValNat.eq_zero_of_not_dvd (show ¬ 3 ∣ 2 by omega)]
  refine ⟨by rw [a_eq]; simp [A, v], fun n hn => ?_, fun n m k hm hk0 hk => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨Q, hQ⟩ : ∃ Q, 3 ^ m = Q + 1 := ⟨3 ^ m - 1, by have := Nat.one_le_pow m 3 (by norm_num); omega⟩
    have hz : (3 : ℤ) ^ m = Q + 1 := by exact_mod_cast hQ
    have := (B m Q hQ 3).1
    rw [h3.1, h3.2] at this
    rw [a_eq, a_eq, Nat.add_sub_cancel, pow_succ, pow_succ, hQ, hz, this]
    push_cast; ring
  · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨Q, hQ⟩ : ∃ Q, 3 ^ m = Q + 1 := ⟨3 ^ m - 1, by have := Nat.one_le_pow m 3 (by norm_num); omega⟩
    have hz : (3 : ℤ) ^ m = Q + 1 := by exact_mod_cast hQ
    have s : ∑ i ∈ Icc 1 n, (A051064 i : ℤ) = S (3 * n) := by
      induction n with
      | zero => simp [S]
      | succ n ih =>
        rw [sum_Icc_succ_top (by omega), ih, show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by ring, (O _).2, (O _).2, (O _).2,
          (z n).1, (z n).2, A051064, v]; ring_nf
    have c : A (3 * n + k) = A (3 * n) - 2 * k * S (3 * n) ∧ S (3 * n + k) = S (3 * n) := by
      obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
      · rw [(O _).1, (O _).2, (z n).1]; norm_num
      · rw [show 3 * n + 2 = 3 * n + 1 + 1 by rfl, (O (3 * n + 1)).1, (O (3 * n + 1)).2, (O _).1, (O _).2,
          (z n).1, (z n).2]; norm_num; ring
    rw [a_eq, a_eq, a_eq, Nat.add_sub_cancel, pow_succ, hQ, hz, s,
      show n * ((Q + 1) * 3) + (Q + 1) * k = (Q + 1) * (3 * n + k) by ring,
      show n * ((Q + 1) * 3) = (Q + 1) * (3 * n) by ring, (B m Q hQ _).1, (B m Q hQ _).1, c.1, c.2]
    push_cast; ring
