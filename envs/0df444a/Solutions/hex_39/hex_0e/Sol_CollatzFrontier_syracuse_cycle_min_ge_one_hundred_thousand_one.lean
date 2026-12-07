-- Prove2me | solution 1 for CollatzFrontier.syracuse_cycle_min_ge_one_hundred_thousand_one
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-07T04:26:00.226485+00:00
-- url     : https://prove2.me/submissions/40623296-a376-4262-b1aa-8ccd222892a6

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum
import Definitions.hex_2d.hex_5f.Def_syracuseStep

open Nat

set_option autoImplicit false

namespace P2MSyracuseCheck

/-- The odd part of `n` when `v₂(n) ≤ 64`, computed with one kernel-accelerated `gcd`. -/
def oddPart (n : ℕ) : ℕ := n / Nat.gcd n (2 ^ 64)

theorem exists_pow_mul_oddPart (n : ℕ) : ∃ e : ℕ, n = 2 ^ e * oddPart n := by
  obtain ⟨e, -, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Nat.gcd_dvd_right n (2 ^ 64))
  refine ⟨e, ?_⟩
  unfold oddPart
  rw [← he, Nat.mul_div_cancel' (Nat.gcd_dvd_left n _)]

theorem ordCompl_two_pow_mul_odd (e y : ℕ) (hy : y % 2 = 1) : ordCompl[2] (2 ^ e * y) = y := by
  have hy0 : y ≠ 0 := by omega
  have hnd : ¬ 2 ∣ y := by omega
  have hfac : (2 ^ e * y).factorization 2 = e := by
    rw [Nat.factorization_mul (by positivity) hy0, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  rw [hfac]
  exact Nat.mul_div_cancel_left y (by positivity)

/-- A computable candidate for one Syracuse step. -/
def syr (x : ℕ) : ℕ := oddPart (3 * x + 1)

/-- Whenever the candidate is odd, it is the Syracuse step. -/
theorem syracuseStep_eq_syr (x : ℕ) (h : syr x % 2 = 1) : syracuseStep x = syr x := by
  obtain ⟨e, he⟩ := exists_pow_mul_oddPart (3 * x + 1)
  have key := ordCompl_two_pow_mul_odd e (syr x) h
  unfold syr at key h ⊢
  rw [← he] at key
  exact key

/-- `descends f m x` certifies that some iterate `T^i x` with `1 ≤ i ≤ f` is below `m`. -/
def descends : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, m, x => (syr x % 2 == 1) && (decide (syr x < m) || descends f m (syr x))

theorem descends_sound : ∀ f m x : ℕ, descends f m x = true → ∃ i : ℕ, syracuseStep^[i] x < m
  | 0, m, x, h => by simp [descends] at h
  | f + 1, m, x, h => by
    simp only [descends, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨hodd, h2⟩ := h
    have hs := syracuseStep_eq_syr x hodd
    rcases h2 with hlt | hrec
    · exact ⟨1, by simpa [hs] using hlt⟩
    · obtain ⟨i, hi⟩ := descends_sound f m _ hrec
      exact ⟨i + 1, by rw [Function.iterate_succ_apply, hs]; exact hi⟩

/-- `allOK k lo` checks every `m` in `[lo, lo + 2^k)`: `m` is even, `m = 1`, or descends. -/
def allOK : ℕ → ℕ → Bool
  | 0, lo => (lo % 2 == 0) || (lo == 1) || descends 1000 lo lo
  | k + 1, lo => allOK k lo && allOK k (lo + 2 ^ k)

theorem allOK_sound : ∀ k lo : ℕ, allOK k lo = true → ∀ m : ℕ, lo ≤ m → m < lo + 2 ^ k →
    m % 2 = 1 → m ≠ 1 → ∃ i : ℕ, syracuseStep^[i] m < m
  | 0, lo, h, m, h1, h2, h3, h4 => by
    have hm : m = lo := by simp at h2; omega
    subst hm
    simp only [allOK, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (h | h) | h
    · omega
    · exact absurd h h4
    · exact descends_sound _ _ _ h
  | k + 1, lo, h, m, h1, h2, h3, h4 => by
    simp only [allOK, Bool.and_eq_true] at h
    by_cases hm : m < lo + 2 ^ k
    · exact allOK_sound k lo h.1 m h1 hm h3 h4
    · refine allOK_sound k (lo + 2 ^ k) h.2 m (by omega) ?_ h3 h4
      rw [pow_succ] at h2
      omega

/-- `[0, 65536)`, `[65536, 98304)` and `[98304, 100352)` cover every `m < 100001`. -/
theorem allOK_check : (allOK 16 0 && allOK 15 65536 && allOK 11 98304) = true := by
  decide +kernel

end P2MSyracuseCheck

open P2MSyracuseCheck in
theorem solution (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 100001 ≤ m := by
  by_contra hlt
  have hlt' : m < 100001 := Nat.lt_of_not_le hlt
  have hodd : m % 2 = 1 := Nat.odd_iff.mp hmodd
  have hc := allOK_check
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hc
  have hdesc : ∃ i : ℕ, syracuseStep^[i] m < m := by
    by_cases ha : m < 65536
    · exact allOK_sound 16 0 h1 m (Nat.zero_le _) (by norm_num; omega) hodd hmne
    · by_cases hb : m < 98304
      · exact allOK_sound 15 65536 h2 m (by omega) (by norm_num; omega) hodd hmne
      · exact allOK_sound 11 98304 h3 m (by omega) (by norm_num; omega) hodd hmne
  obtain ⟨i, hi⟩ := hdesc
  exact absurd (hmin i) (by omega)
