-- Prove2me | solution 1 for MindUpload.ParticipantSpread.sharpRepeatedTestConcentration
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-10T15:38:56.358239+00:00
-- url     : https://prove2.me/submissions/00055765-15b2-4aeb-bdbf-8880a0b31f79

import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

private lemma div_mod_eq_of_add_lt {n q s : ℕ} (hn : 0 < n) (hs : s < n) :
    (q * n + s) / n = q ∧ (q * n + s) % n = s := by
  have h1 : q * n + s = s + n * q := by ring
  constructor
  · rw [h1, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hs, zero_add]
  · rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]

private lemma boundFun_add_le {n a x : ℕ} (hn : 0 < n) (hx : x ≤ n) :
    (a / n) * n ^ 2 + (a % n) ^ 2 + x ^ 2 ≤
      ((a + x) / n) * n ^ 2 + ((a + x) % n) ^ 2 := by
  set q' := a / n with hq'_def
  set r' := a % n with hr'_def
  have ha : a = q' * n + r' := by
    rw [hq'_def, hr'_def, Nat.mul_comm (a / n) n]
    exact (Nat.div_add_mod a n).symm
  have hr' : r' < n := Nat.mod_lt a hn
  by_cases hcase : r' + x < n
  · have hK : a + x = q' * n + (r' + x) := by omega
    have hd := div_mod_eq_of_add_lt (n := n) (q := q') (s := r' + x) hn hcase
    rw [hK, hd.1, hd.2]
    have hsq : (r' + x) ^ 2 = r' ^ 2 + x ^ 2 + 2 * r' * x := by ring
    omega
  · have hge : n ≤ r' + x := by omega
    set s := r' + x - n with hs_def
    have hs_lt : s < n := by omega
    have hrx : r' + x = n + s := by omega
    have hK : a + x = (q' + 1) * n + s := by
      have h1 : (q' + 1) * n = q' * n + n := by ring
      omega
    have hd := div_mod_eq_of_add_lt (n := n) (q := q' + 1) (s := s) hn hs_lt
    rw [hK, hd.1, hd.2]
    have key : r' ^ 2 + x ^ 2 + 2 * ((n - r') * (n - x)) = n ^ 2 + s ^ 2 := by
      have hcast :
          ((r' ^ 2 + x ^ 2 + 2 * ((n - r') * (n - x)) : ℕ) : ℤ) =
            ((n ^ 2 + s ^ 2 : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub (le_of_lt hr'), Nat.cast_sub hx]
        have hs_int : (s : ℤ) = (r' : ℤ) + x - n := by
          have h1 : ((r' + x : ℕ) : ℤ) = (n : ℤ) + s := by exact_mod_cast hrx
          push_cast at h1 ⊢
          linarith
        rw [hs_int]
        ring
      exact_mod_cast hcast
    have hqq : (q' + 1) * n ^ 2 = q' * n ^ 2 + n ^ 2 := by ring
    omega

private lemma sum_sq_le_bound :
    ∀ (n : ℕ) (xs : List ℕ) (K : ℕ), 0 < n → (∀ x ∈ xs, x ≤ n) →
      xs.sum = K → (xs.map (fun x => x ^ 2)).sum ≤ (K / n) * n ^ 2 + (K % n) ^ 2 := by
  intro n xs
  induction xs with
  | nil =>
      intro K _ _ hsum
      simp only [List.sum_nil] at hsum
      subst hsum
      simp
  | cons y ys ih =>
      intro K hn hle hsum
      have hy : y ≤ n := hle y (by simp)
      have hys : ∀ x ∈ ys, x ≤ n :=
        fun x hx => hle x (List.mem_cons_of_mem y hx)
      have hsum_tail : ys.sum = K - y := by
        simp only [List.sum_cons] at hsum
        omega
      have hKy : ys.sum + y = K := by
        simp only [List.sum_cons] at hsum
        omega
      have hpeel := boundFun_add_le (n := n) (a := ys.sum) (x := y) hn hy
      rw [hKy] at hpeel
      have iht := ih (K - y) hn hys hsum_tail
      rw [← hsum_tail] at iht
      simp only [List.map_cons, List.sum_cons]
      omega

private lemma exists_attain (n m K : ℕ) (hn : 0 < n) (hK : K ≤ m * n) :
    ∃ xs : List ℕ, xs.length = m ∧ (∀ x ∈ xs, x ≤ n) ∧ xs.sum = K ∧
      (xs.map (fun x => x ^ 2)).sum = (K / n) * n ^ 2 + (K % n) ^ 2 := by
  set q := K / n with hq_def
  set r := K % n with hr_def
  have hKeq : q * n + r = K := by
    rw [hq_def, hr_def, Nat.mul_comm (K / n) n]
    exact Nat.div_add_mod K n
  have hr_lt : r < n := Nat.mod_lt K hn
  by_cases hr0 : r = 0
  · have hqm : q ≤ m := by
      have h1 : q * n ≤ m * n := by omega
      exact Nat.le_of_mul_le_mul_right h1 hn
    refine ⟨List.replicate q n ++ List.replicate (m - q) 0, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_replicate]
      omega
    · intro x hx
      rw [List.mem_append, List.mem_replicate, List.mem_replicate] at hx
      rcases hx with ⟨_, h1⟩ | ⟨_, h1⟩
      · omega
      · omega
    · simp only [List.sum_append, List.sum_replicate, nsmul_eq_mul, Nat.cast_id, mul_zero, add_zero]
      omega
    · simp only [List.map_append, List.map_replicate, List.sum_append,
        List.sum_replicate, nsmul_eq_mul, Nat.cast_id, mul_zero, add_zero]
      rw [hr0]
      simp
  · have hrpos : 0 < r := by omega
    have hqm : q < m := by
      have h1 : q * n < m * n := by omega
      exact Nat.lt_of_mul_lt_mul_right h1
    refine ⟨List.replicate q n ++ [r] ++ List.replicate (m - (q + 1)) 0, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_replicate, List.length_cons,
        List.length_nil]
      omega
    · intro x hx
      simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (⟨_, h1⟩ | h1) | ⟨_, h1⟩
      · omega
      · rw [h1]; exact le_of_lt hr_lt
      · omega
    · simp only [List.sum_append, List.sum_replicate, nsmul_eq_mul, Nat.cast_id, mul_zero, add_zero,
        List.sum_cons, List.sum_nil, add_zero]
      omega
    · simp only [List.map_append, List.map_replicate, List.sum_append,
        List.sum_replicate, nsmul_eq_mul, Nat.cast_id, mul_zero, add_zero,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      ring

theorem solution (n m K : ℕ) (hn : 0 < n) (hK : K ≤ m * n) :
    let B := (K / n) * n ^ 2 + (K % n) ^ 2
    (∀ xs : List ℕ, xs.length = m → (∀ x ∈ xs, x ≤ n) → xs.sum = K →
      (xs.map (fun x => x ^ 2)).sum ≤ B) ∧
    (∃ xs : List ℕ, xs.length = m ∧ (∀ x ∈ xs, x ≤ n) ∧ xs.sum = K ∧
      (xs.map (fun x => x ^ 2)).sum = B) := by
  show (∀ xs : List ℕ, xs.length = m → (∀ x ∈ xs, x ≤ n) → xs.sum = K →
      (xs.map (fun x => x ^ 2)).sum ≤ (K / n) * n ^ 2 + (K % n) ^ 2) ∧
    (∃ xs : List ℕ, xs.length = m ∧ (∀ x ∈ xs, x ≤ n) ∧ xs.sum = K ∧
      (xs.map (fun x => x ^ 2)).sum = (K / n) * n ^ 2 + (K % n) ^ 2)
  constructor
  · intro xs _ hle hsum
    exact sum_sq_le_bound n xs K hn hle hsum
  · exact exists_attain n m K hn hK
