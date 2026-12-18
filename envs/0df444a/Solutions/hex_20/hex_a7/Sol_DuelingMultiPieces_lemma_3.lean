-- Prove2me | solution 1 for DuelingMultiPieces.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:53:19.726487+00:00
-- url     : https://prove2.me/submissions/8e8a1f5c-8288-4842-85c0-3d343f1fa04e

import Mathlib

open Finset

namespace L3Aux

/-- Number of subsets of `I` of size `< r` is at most `∑_{j<r} C(|I|, j)`. -/
lemma card_small_subsets (I : Finset ℕ) (r : ℕ) :
    ((I.powerset).filter (fun D => D.card < r)).card ≤ ∑ j ∈ range r, I.card.choose j := by
  calc ((I.powerset).filter (fun D => D.card < r)).card
      ≤ ((range r).biUnion (fun j => I.powersetCard j)).card := by
        apply card_le_card
        intro D hD
        simp only [mem_filter, mem_powerset] at hD
        simp only [mem_biUnion, mem_range, mem_powersetCard]
        exact ⟨D.card, hD.2, hD.1, rfl⟩
    _ ≤ ∑ j ∈ range r, (I.powersetCard j).card := card_biUnion_le
    _ = ∑ j ∈ range r, I.card.choose j := by
        simp [card_powersetCard]

/-- The bad choices of a block (too close to the bit vector `a` on `I`). -/
lemma card_bad (I : Finset ℕ) (a : ℕ → Bool) (r : ℕ) :
    ((I.powerset).filter
      (fun V => (I.filter (fun j => decide (j ∈ V) ≠ a j)).card < r)).card ≤
      ∑ j ∈ range r, I.card.choose j := by
  refine le_trans ?_ (card_small_subsets I r)
  apply card_le_card_of_injOn (fun V => I.filter (fun j => decide (j ∈ V) ≠ a j))
  · intro V hV
    simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq] at hV
    simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq]
    exact ⟨filter_subset _ _, hV.2⟩
  · intro V hV V' hV' h
    simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq] at hV hV'
    ext j
    constructor
    · intro hj
      have hjI : j ∈ I := hV.1 hj
      have := congrArg (fun S => j ∈ S) h
      simp only [mem_filter, hjI, true_and, eq_iff_iff] at this
      by_contra hj'
      cases ha : a j <;> simp_all
    · intro hj
      have hjI : j ∈ I := hV'.1 hj
      have := congrArg (fun S => j ∈ S) h
      simp only [mem_filter, hjI, true_and, eq_iff_iff] at this
      by_contra hj'
      cases ha : a j <;> simp_all

/-- Generating-function bound: `(∑_{j<r} C(N,j)) · 9^(N-r) ≤ 10^N`. -/
lemma sum_choose_mul_le (N r : ℕ) (hr : r ≤ N) :
    (∑ j ∈ range r, N.choose j) * 9 ^ (N - r) ≤ 10 ^ N := by
  have h10 : (10 : ℕ) ^ N = ∑ j ∈ range (N + 1), 1 ^ j * 9 ^ (N - j) * N.choose j := by
    rw [show (10 : ℕ) = 1 + 9 by norm_num, add_pow]; simp only [Nat.cast_id]
  rw [h10, sum_mul]
  calc ∑ j ∈ range r, N.choose j * 9 ^ (N - r)
      ≤ ∑ j ∈ range r, 1 ^ j * 9 ^ (N - j) * N.choose j := by
        apply sum_le_sum
        intro j hj
        rw [mem_range] at hj
        rw [one_pow, one_mul, mul_comm]
        apply Nat.mul_le_mul_right
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ ∑ j ∈ range (N + 1), 1 ^ j * 9 ^ (N - j) * N.choose j := by
        apply sum_le_sum_of_subset
        intro j hj
        simp only [mem_range] at hj ⊢
        omega

/-- Existence of a good block for `M` given vectors. -/
lemma exists_block (I : Finset ℕ) (r M : ℕ) (a : ℕ → ℕ → Bool)
    (hM : M * ∑ j ∈ range r, I.card.choose j < 2 ^ I.card) :
    ∃ V ⊆ I, ∀ i < M, r ≤ (I.filter (fun j => decide (j ∈ V) ≠ a i j)).card := by
  by_contra hcon
  push_neg at hcon
  have hsub : I.powerset ⊆ (range M).biUnion (fun i => (I.powerset).filter
      (fun V => (I.filter (fun j => decide (j ∈ V) ≠ a i j)).card < r)) := by
    intro V hV
    obtain ⟨i, hi, h⟩ := hcon V (mem_powerset.1 hV)
    simp only [mem_biUnion, mem_range, mem_filter]
    exact ⟨i, hi, hV, h⟩
  have h1 := card_le_card hsub
  rw [card_powerset] at h1
  have h2 := h1.trans card_biUnion_le
  have h3 : ∑ i ∈ range M, ((I.powerset).filter
      (fun V => (I.filter (fun j => decide (j ∈ V) ≠ a i j)).card < r)).card ≤
      ∑ i ∈ range M, ∑ j ∈ range r, I.card.choose j :=
    sum_le_sum (fun i _ => card_bad I (a i) r)
  rw [sum_const, card_range, smul_eq_mul] at h3
  omega

/-- The numeric inequality for block size `5n`, `n = 2p`, `r = p`, `M = 2·4^n`. -/
lemma numeric (p : ℕ) (hp : 1 ≤ p) :
    2 * 4 ^ (2 * p) * ∑ j ∈ range p, (5 * (2 * p)).choose j < 2 ^ (5 * (2 * p)) := by
  have hb := sum_choose_mul_le (5 * (2 * p)) p (by omega)
  set S := ∑ j ∈ range p, (5 * (2 * p)).choose j
  have hpos : 0 < 9 ^ (5 * (2 * p) - p) := by positivity
  -- 2·4^(2p)·10^(10p) < 2^(10p)·9^(9p)
  have key : 2 * 4 ^ (2 * p) * 10 ^ (5 * (2 * p)) < 2 ^ (5 * (2 * p)) * 9 ^ (5 * (2 * p) - p) := by
    have e1 : 2 * 4 ^ (2 * p) * 10 ^ (5 * (2 * p)) = 2 * (16 * 10 ^ 10) ^ p := by
      rw [show 5 * (2 * p) = 10 * p by ring, pow_mul, pow_mul, mul_pow]; norm_num; ring
    have e2 : 2 ^ (5 * (2 * p)) * 9 ^ (5 * (2 * p) - p) = (1024 * 9 ^ 9) ^ p := by
      rw [show 5 * (2 * p) - p = 9 * p by omega, show 5 * (2 * p) = 10 * p by ring, pow_mul,
        pow_mul, mul_pow]; norm_num
    rw [e1, e2]
    calc 2 * (16 * 10 ^ 10) ^ p ≤ 2 ^ p * (16 * 10 ^ 10) ^ p := by
          apply Nat.mul_le_mul_right
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
      _ = (2 * (16 * 10 ^ 10)) ^ p := by rw [mul_pow (2 : ℕ)]
      _ < (1024 * 9 ^ 9) ^ p := by
          apply Nat.pow_lt_pow_left (by norm_num) (by omega)
  have : 2 * 4 ^ (2 * p) * S * 9 ^ (5 * (2 * p) - p) < 2 ^ (5 * (2 * p)) * 9 ^ (5 * (2 * p) - p) := by
    calc 2 * 4 ^ (2 * p) * S * 9 ^ (5 * (2 * p) - p)
        = 2 * 4 ^ (2 * p) * (S * 9 ^ (5 * (2 * p) - p)) := by ring
      _ ≤ 2 * 4 ^ (2 * p) * 10 ^ (5 * (2 * p)) := Nat.mul_le_mul_left _ hb
      _ < _ := key
  exact lt_of_mul_lt_mul_right this (Nat.zero_le _)

end L3Aux

open L3Aux in
theorem solution :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ a : ℕ → ℕ → Bool, ∃ s : ℕ → Bool,
      ∀ n : ℕ, n₀ ≤ n → (∃ m : ℕ, n = 2 ^ m) → ∀ i : ℕ, i < 2 * 2 ^ (2 * n) →
        (n : ℝ) / 2 ≤ (((Finset.range (10 * n)).filter (fun j => s j ≠ a i j)).card : ℝ) := by
  refine ⟨2, by norm_num, fun a => ?_⟩
  -- a good block for every `m ≥ 1`, `n = 2^m`, `I = [5n, 10n)`
  have hblock : ∀ m : ℕ, ∃ V ⊆ Finset.Ico (5 * 2 ^ m) (10 * 2 ^ m), 1 ≤ m →
      ∀ i < 2 * 2 ^ (2 * 2 ^ m), 2 ^ m / 2 ≤
        ((Finset.Ico (5 * 2 ^ m) (10 * 2 ^ m)).filter (fun j => decide (j ∈ V) ≠ a i j)).card := by
    intro m
    by_cases hm : 1 ≤ m
    · obtain ⟨p, hp⟩ : ∃ p, 2 ^ m = 2 * p := ⟨2 ^ (m - 1), by
        rw [← pow_succ', Nat.sub_add_cancel hm]⟩
      have hp1 : 1 ≤ p := by
        have : 2 ≤ 2 ^ m := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
        omega
      have hcard : (Finset.Ico (5 * 2 ^ m) (10 * 2 ^ m)).card = 5 * (2 * p) := by
        rw [Nat.card_Ico, hp]; omega
      have hM : 2 * 2 ^ (2 * 2 ^ m) = 2 * 4 ^ (2 * p) := by
        rw [hp, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      obtain ⟨V, hV, hgood⟩ := exists_block (Finset.Ico (5 * 2 ^ m) (10 * 2 ^ m)) p
        (2 * 2 ^ (2 * 2 ^ m)) a (by rw [hcard, hM]; exact numeric p hp1)
      refine ⟨V, hV, fun _ i hi => ?_⟩
      have hp2 : 2 ^ m / 2 = p := by rw [hp, Nat.mul_div_cancel_left _ (by norm_num)]
      rw [hp2]
      exact hgood i hi
    · exact ⟨∅, Finset.empty_subset _, fun h => absurd h hm⟩
  choose V hVsub hV using hblock
  refine ⟨fun j => decide (j ∈ V (Nat.log 2 (j / 5))), ?_⟩
  rintro n hn ⟨m, rfl⟩ i hi
  have hm : 1 ≤ m := by
    by_contra h
    push_neg at h
    interval_cases m
    norm_num at hn
  have hlog : ∀ j ∈ Finset.Ico (5 * 2 ^ m) (10 * 2 ^ m), Nat.log 2 (j / 5) = m := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    rw [Nat.log_eq_iff (Or.inl (by omega))]
    constructor
    · exact (Nat.le_div_iff_mul_le (by norm_num)).2 (by linarith)
    · rw [pow_succ]
      exact (Nat.div_lt_iff_lt_mul (by norm_num)).2 (by linarith)
  have hsub : (Finset.Ico (5 * 2 ^ m) (10 * 2 ^ m)).filter (fun j => decide (j ∈ V m) ≠ a i j) ⊆
      (Finset.range (10 * 2 ^ m)).filter
        (fun j => decide (j ∈ V (Nat.log 2 (j / 5))) ≠ a i j) := by
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_range.2 (Finset.mem_Ico.1 hj.1).2, ?_⟩
    rw [hlog j hj.1]
    exact hj.2
  have h1 := Finset.card_le_card hsub
  have h2 := hV m hm i hi
  have h3 : ((2 ^ m : ℕ) : ℝ) / 2 = ((2 ^ m / 2 : ℕ) : ℝ) := by
    obtain ⟨q, hq⟩ : ∃ q, 2 ^ m = 2 * q := ⟨2 ^ (m - 1), by rw [← pow_succ', Nat.sub_add_cancel hm]⟩
    rw [hq, Nat.mul_div_cancel_left _ (by norm_num)]
    push_cast; ring
  rw [h3]
  exact_mod_cast h2.trans h1
