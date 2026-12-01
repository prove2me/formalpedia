-- Prove2me | solution 1 for DeepQOperator.candidate_event
-- status  : ACCEPTED   (prove)
-- author  : @jdenwood
-- created : 2026-12-01T05:39:58.137437+00:00
-- url     : https://prove2.me/submissions/ea842af1-9a69-41d8-8dcf-155f1cf2c23e

import Mathlib
import Definitions.hex_a6.hex_45.Def_DeepQOperator_Family

open Finset

namespace Sol_DQ_candidate_event
open DeepQOperator

/-- Walsh word on naturals. -/
noncomputable def W (r i v : ℕ) : ℝ :=
  (-1 : ℝ) ^ ((Finset.range r).filter (fun k => (i.testBit k && v.testBit k) = true)).card

lemma walsh_eq (r i : ℕ) (v : Fin (2 ^ r)) : walsh r i v = W r i v := rfl

lemma W_sq (r i v : ℕ) : W r i v * W r i v = 1 := by
  unfold W; rw [← pow_add, ← two_mul, pow_mul]; norm_num

lemma W_cases (r i v : ℕ) : W r i v = 1 ∨ W r i v = -1 := by
  unfold W; exact neg_one_pow_eq_or ℝ _

lemma W_succ (r i v : ℕ) :
    W (r + 1) i v = W r i v * (if (i.testBit r && v.testBit r) = true then -1 else 1) := by
  unfold W
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp), pow_succ]
  · simp

lemma W_low (r i v : ℕ) (hv : v < 2 ^ r) :
    W (r + 1) i v = W r i v := by
  rw [W_succ, Nat.testBit_eq_false_of_lt hv]; simp

lemma W_high (r i v : ℕ) (hv : v < 2 ^ r) :
    W (r + 1) i (2 ^ r + v) = W r i v * (if i.testBit r = true then -1 else 1) := by
  rw [W_succ, Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hv]
  congr 1
  · unfold W
    congr 2
    apply Finset.filter_congr
    intro k hk
    rw [Finset.mem_range] at hk
    rw [Nat.testBit_two_pow_add_gt hk]
  · simp

lemma sum_W (r i j : ℕ) :
    ∑ v ∈ Finset.range (2 ^ r), W r i v * W r j v =
      if (∀ k < r, i.testBit k = j.testBit k) then (2 ^ r : ℝ) else 0 := by
  induction r with
  | zero => simp [W]
  | succ r ih =>
    rw [pow_succ, mul_two, Finset.sum_range_add]
    have h1 : ∑ v ∈ Finset.range (2 ^ r), W (r + 1) i v * W (r + 1) j v
        = ∑ v ∈ Finset.range (2 ^ r), W r i v * W r j v := by
      apply Finset.sum_congr rfl
      intro v hv; rw [Finset.mem_range] at hv
      rw [W_low _ _ _ hv, W_low _ _ _ hv]
    have h2 : ∑ v ∈ Finset.range (2 ^ r), W (r + 1) i (2 ^ r + v) * W (r + 1) j (2 ^ r + v)
        = (∑ v ∈ Finset.range (2 ^ r), W r i v * W r j v) *
          ((if i.testBit r = true then -1 else 1) * (if j.testBit r = true then -1 else 1)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro v hv; rw [Finset.mem_range] at hv
      rw [W_high _ _ _ hv, W_high _ _ _ hv]; ring
    rw [h1, h2, ih]
    have key : (∀ k < r + 1, i.testBit k = j.testBit k) ↔
        ((∀ k < r, i.testBit k = j.testBit k) ∧ i.testBit r = j.testBit r) := by
      constructor
      · intro h; exact ⟨fun k hk => h k (by omega), h r (by omega)⟩
      · rintro ⟨h, h'⟩ k hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
        · exact h k hk
        · subst hk; exact h'
    by_cases hA : ∀ k < r, i.testBit k = j.testBit k
    · by_cases hB : i.testBit r = j.testBit r
      · rw [if_pos hA, if_pos (key.mpr ⟨hA, hB⟩), hB]; split_ifs <;> ring
      · rw [if_pos hA, if_neg (fun h => hB (key.mp h).2)]
        cases hi : i.testBit r <;> cases hj : j.testBit r <;> simp_all
    · rw [if_neg hA, if_neg (fun h => hA (key.mp h).1)]; ring

lemma exists_bit_ne (r i j : ℕ) (hi : i < 2 ^ r) (hj : j < 2 ^ r) (hij : i ≠ j) :
    ¬ ∀ k < r, i.testBit k = j.testBit k := by
  intro h
  apply hij
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < r
  · exact h k hk
  · have h2 : 2 ^ r ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_eq_false_of_lt (by omega), Nat.testBit_eq_false_of_lt (by omega)]

theorem orth (r i j : ℕ) (hi : i < 2 ^ r) (hj : j < 2 ^ r) (hij : i ≠ j) :
    ∑ v : Fin (2 ^ r), walsh r i v * walsh r j v = 0 := by
  simp only [walsh_eq]
  rw [Fin.sum_univ_eq_sum_range (fun v => W r i v * W r j v), sum_W,
    if_neg (exists_bit_ne r i j hi hj hij)]

theorem norm_sq (r i : ℕ) : ∑ v : Fin (2 ^ r), walsh r i v * walsh r i v = (2 ^ r : ℝ) := by
  simp only [walsh_eq, W_sq]; simp


/-- Orthogonality for payload indices `i, j : Fin m` (both `< n = 2^r`). -/
lemma orth_fin (m : ℕ) (i j : Fin m) :
    ∑ v : Addr m, walsh (rr m) i v * walsh (rr m) j v = if i = j then (nn m : ℝ) else 0 := by
  have hm : m ≤ 2 ^ rr m := Nat.le_pow_clog (by norm_num) m
  split_ifs with h
  · subst h; rw [norm_sq]; simp
  · exact orth _ _ _ (by omega) (by omega) (fun e => h (Fin.ext e))

/-- Bessel: `Σ_i (c_iᵀa)² ≤ n Σ_v a_v²`. -/
lemma bessel (m : ℕ) (a : Addr m → ℝ) :
    ∑ i : Fin m, (∑ v : Addr m, walsh (rr m) i v * a v) ^ 2 ≤ (nn m : ℝ) * ∑ v : Addr m, a v ^ 2 := by
  set n : ℝ := (nn m : ℝ) with hn
  have hnpos : 0 < n := by rw [hn]; positivity
  set s : Fin m → ℝ := fun i => ∑ v : Addr m, walsh (rr m) i v * a v with hs
  have hquad : ∑ v : Addr m, (∑ i : Fin m, s i * walsh (rr m) i v) ^ 2 = n * ∑ i : Fin m, s i ^ 2 := by
    simp_rw [sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    have : ∀ i : Fin m, ∑ v : Addr m, ∑ j : Fin m, s i * walsh (rr m) i v * (s j * walsh (rr m) j v)
        = n * (s i * s i) := by
      intro i
      rw [Finset.sum_comm]
      have : ∀ j : Fin m, ∑ v : Addr m, s i * walsh (rr m) i v * (s j * walsh (rr m) j v)
          = s i * s j * (if i = j then n else 0) := by
        intro j; rw [← orth_fin, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro v _; ring
      simp_rw [this]
      simp [Finset.sum_ite_eq]; ring
    simp_rw [this, ← Finset.mul_sum]
  have hcross : ∑ v : Addr m, a v * (∑ i : Fin m, s i * walsh (rr m) i v) = ∑ i : Fin m, s i ^ 2 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [sq, hs, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro v _; ring
  have h0 : 0 ≤ ∑ v : Addr m, (n * a v - ∑ i : Fin m, s i * walsh (rr m) i v) ^ 2 :=
    Finset.sum_nonneg (fun v _ => sq_nonneg _)
  have hexp : ∑ v : Addr m, (n * a v - ∑ i : Fin m, s i * walsh (rr m) i v) ^ 2
      = n ^ 2 * ∑ v : Addr m, a v ^ 2 - 2 * n * ∑ v : Addr m, a v * (∑ i : Fin m, s i * walsh (rr m) i v)
        + ∑ v : Addr m, (∑ i : Fin m, s i * walsh (rr m) i v) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro v _; ring
  rw [hexp, hcross, hquad] at h0
  have : n * ∑ i : Fin m, s i ^ 2 ≤ n * (n * ∑ v : Addr m, a v ^ 2) := by nlinarith
  exact le_of_mul_le_mul_left this hnpos

lemma sum_b_sq (m : ℕ) (θ : Coord m → ℝ) (hθ : θ ∈ Pcb m) :
    ∑ i : Fin m, bScore m i θ ^ 2 ≤ 1 / 4 := by
  have hnpos : (0 : ℝ) < (nn m : ℝ) := by positivity
  have hb := bessel m (fun v => θ (Sum.inl v))
  have ha : ∑ v : Addr m, θ (Sum.inl v) ^ 2 ≤ (nn m : ℝ) := by
    calc ∑ v : Addr m, θ (Sum.inl v) ^ 2 ≤ ∑ _v : Addr m, (1 : ℝ) := by
          apply Finset.sum_le_sum; intro v _
          have := hθ.1 v
          rw [sq_le_one_iff_abs_le_one, abs_le]; exact ⟨this.1, this.2⟩
      _ = (nn m : ℝ) := by simp
  unfold bScore
  simp_rw [div_pow, ← Finset.sum_div]
  rw [div_le_iff₀ (by positivity)]
  nlinarith

lemma fold_eq_of_low {ι : Type*} [DecidableEq ι] (J K : Finset ι) (hJK : J ⊆ K) (c : ℝ) (f : ι → ℝ)
    (hlow : ∀ i ∈ K, i ∉ J → f i ≤ c) : J.fold max c f = K.fold max c f := by
  apply le_antisymm
  · rw [Finset.fold_max_le]
    refine ⟨(Finset.le_fold_max _).mpr (Or.inl le_rfl), fun x hx => ?_⟩
    exact (Finset.le_fold_max _).mpr (Or.inr ⟨x, hJK hx, le_rfl⟩)
  · rw [Finset.fold_max_le]
    have hc : c ≤ J.fold max c f := (Finset.le_fold_max _).mpr (Or.inl le_rfl)
    refine ⟨hc, fun x hx => ?_⟩
    by_cases hxJ : x ∈ J
    · exact (Finset.le_fold_max _).mpr (Or.inr ⟨x, hxJ, le_rfl⟩)
    · exact (hlow x hx hxJ).trans hc

end Sol_DQ_candidate_event

open Finset in
open DeepQOperator in
theorem solution (m : ℕ) (hm : 2 ≤ m) (θ : Coord m → ℝ) (hθ : θ ∈ Pcb m)
    (bt : Fin m → ℝ) (hbt : ∀ i, |bt i - bScore m i θ| ≤ 1 / 16) :
    (∀ i, 3 / 16 < bScore m i θ → i ∈ univ.filter (fun i => (1 / 8 : ℝ) ≤ bt i)) ∧
    (∀ i ∈ univ.filter (fun i => (1 / 8 : ℝ) ≤ bt i), 1 / 16 ≤ bScore m i θ) ∧
    ((univ.filter (fun i => (1 / 8 : ℝ) ≤ bt i)).card : ℝ) / 256 ≤
      ∑ i ∈ univ.filter (fun i => (1 / 8 : ℝ) ≤ bt i), bScore m i θ ^ 2 ∧
    ∑ i ∈ univ.filter (fun i => (1 / 8 : ℝ) ≤ bt i), bScore m i θ ^ 2 ≤ 1 / 4 ∧
    (univ.filter (fun i => (1 / 8 : ℝ) ≤ bt i)).card ≤ 64 ∧
    (∀ i, i ∉ univ.filter (fun i => (1 / 8 : ℝ) ≤ bt i) → bScore m i θ < 3 / 16) ∧
    rowAOn m (univ.filter (fun i => (1 / 8 : ℝ) ≤ bt i)) θ = rowA m θ ∧
    rowBOn m (univ.filter (fun i => (1 / 8 : ℝ) ≤ bt i)) θ = rowB m θ := by
  set J := univ.filter (fun i => (1 / 8 : ℝ) ≤ bt i) with hJ
  have hb : ∀ i, bt i - 1 / 16 ≤ bScore m i θ ∧ bScore m i θ ≤ bt i + 1 / 16 := by
    intro i; have := abs_le.mp (hbt i); constructor <;> linarith [this.1, this.2]
  have h1 : ∀ i, 3 / 16 < bScore m i θ → i ∈ J := by
    intro i hi; rw [hJ, Finset.mem_filter]; exact ⟨Finset.mem_univ _, by linarith [hb i]⟩
  have h2 : ∀ i ∈ J, 1 / 16 ≤ bScore m i θ := by
    intro i hi; rw [hJ, Finset.mem_filter] at hi; linarith [hb i, hi.2]
  have h3 : (J.card : ℝ) / 256 ≤ ∑ i ∈ J, bScore m i θ ^ 2 := by
    have : ∑ _i ∈ J, (1 / 256 : ℝ) ≤ ∑ i ∈ J, bScore m i θ ^ 2 := by
      apply Finset.sum_le_sum; intro i hi
      have := h2 i hi; nlinarith
    simpa [div_eq_mul_inv] using this
  have h4 : ∑ i ∈ J, bScore m i θ ^ 2 ≤ 1 / 4 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J) (fun i _ _ => sq_nonneg _)).trans
      (Sol_DQ_candidate_event.sum_b_sq m θ hθ)
  have h5 : J.card ≤ 64 := by
    have : (J.card : ℝ) ≤ 64 := by linarith
    exact_mod_cast this
  have h6 : ∀ i, i ∉ J → bScore m i θ < 3 / 16 := by
    intro i hi
    rw [hJ, Finset.mem_filter, not_and] at hi
    have := hi (Finset.mem_univ _); push Not at this; linarith [hb i]
  refine ⟨h1, h2, h3, h4, h5, h6, ?_, ?_⟩
  · unfold rowA rowAOn
    apply Sol_DQ_candidate_event.fold_eq_of_low _ _ (Finset.subset_univ _)
    intro i _ hi
    have := h6 i hi
    have hz := (hθ.2 i).2
    linarith
  · unfold rowB rowBOn
    apply Sol_DQ_candidate_event.fold_eq_of_low _ _ (Finset.subset_univ _)
    intro i _ hi
    have := h6 i hi
    linarith
