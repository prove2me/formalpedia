-- Prove2me | solution 1 for LefebvreVariations.perfect_code_binary_le_seven
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-28T14:51:56.98605+00:00
-- url     : https://prove2.me/submissions/7107abf8-570e-4eed-bb93-b49f376e9b25

import Mathlib

lemma sum_eq_hd {n : ℕ} (x y : Fin n → Fin 2) :
    (∑ i, if x i ≠ y i then 1 else 0) = hammingDist x y := by
  rw [hammingDist, Finset.card_filter]

def ball {n : ℕ} (c : Fin n → Fin 2) : Finset (Fin n → Fin 2) :=
  Finset.univ.filter (fun x => hammingDist x c ≤ 1)

lemma packing {n : ℕ} (C : Finset (Fin n → Fin 2))
    (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 3 ≤ hammingDist x y)
    (hball : ∀ c : Fin n → Fin 2, (ball c).card = n + 1) : C.card * (n + 1) ≤ 2 ^ n := by
  have hdisj : (C : Set (Fin n → Fin 2)).PairwiseDisjoint ball := by
    intro x hx y hy hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro z hzx hzy
    simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at hzx hzy
    have h1 := hammingDist_triangle x z y
    have h3 := hC x hx y hy hxy
    rw [hammingDist_comm x z] at h1
    omega
  calc C.card * (n + 1) = ∑ c ∈ C, (ball c).card := by
        rw [Finset.sum_congr rfl (fun c _ => hball c), Finset.sum_const, smul_eq_mul]
    _ = (C.biUnion ball).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (Finset.univ : Finset (Fin n → Fin 2)).card := Finset.card_le_univ _
    _ = 2 ^ n := by simp

lemma no_perfect {n : ℕ} (hball : ∀ c : Fin n → Fin 2, (ball c).card = n + 1)
    (hnd : ¬ (n + 1) ∣ 2 ^ n) :
    ¬ ∃ (C : Finset (Fin n → Fin 2)),
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → 3 ≤ ∑ i, if x i ≠ y i then 1 else 0) ∧
      (Finset.univ (α := Fin n → Fin 2)).card ≤ C.card * (1 + n * (2 - 1)) := by
  rintro ⟨C, hC, hge⟩
  simp only [sum_eq_hd] at hC
  have hp := packing C hC hball
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hge
  have e : 1 + n * (2 - 1) = n + 1 := by omega
  rw [e] at hge
  have heq : C.card * (n + 1) = 2 ^ n := le_antisymm hp hge
  exact hnd ⟨C.card, by rw [← heq, mul_comm]⟩

lemma no_k (n : ℕ) (hn0 : 1 ≤ n) (hn : n ≤ 7) (h1 : n ≠ 1) (h3 : n ≠ 3) (h7 : n ≠ 7) :
    ¬ ∃ k : ℕ, n = (2 ^ k - 1) / (2 - 1) := by
  rintro ⟨k, hk⟩
  simp only [Nat.sub_self, Nat.add_one_sub_one, Nat.div_one] at hk
  have hk4 : k < 4 := by
    by_contra hc; push_neg at hc
    have : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hc
    omega
  interval_cases k <;> omega

theorem solution (n : ℕ) (hn : 1 ≤ n) (hn7 : n ≤ 7) (q : ℕ) (hq : 2 ≤ q)
    (hq2 : q = 2) :
    (∃ (C : Finset (Fin n → Fin q)),
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → 3 ≤ ∑ i, if x i ≠ y i then 1 else 0) ∧
      (Finset.univ (α := Fin n → Fin q)).card ≤ C.card * (1 + n * (q - 1))) ↔
    ∃ k : ℕ, n = (q ^ k - 1) / (q - 1) := by
  subst hq2
  interval_cases n
  · exact iff_of_true ⟨{![0]}, by decide, by decide⟩ ⟨1, by norm_num⟩
  · exact iff_of_false (no_perfect (by decide +kernel) (by decide)) (no_k 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · exact iff_of_true ⟨{![0, 0, 0], ![1, 1, 1]}, by decide +kernel, by decide +kernel⟩ ⟨2, by norm_num⟩
  · exact iff_of_false (no_perfect (by decide +kernel) (by decide)) (no_k 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · exact iff_of_false (no_perfect (by decide +kernel) (by decide)) (no_k 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · exact iff_of_false (no_perfect (by decide +kernel) (by decide)) (no_k 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · exact iff_of_true ⟨({![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 1, 1, 1], ![0, 0, 1, 0, 1, 1, 0], ![0, 0, 1, 1, 0, 0, 1], ![0, 1, 0, 0, 1, 0, 1], ![0, 1, 0, 1, 0, 1, 0], ![0, 1, 1, 0, 0, 1, 1], ![0, 1, 1, 1, 1, 0, 0], ![1, 0, 0, 0, 0, 1, 1], ![1, 0, 0, 1, 1, 0, 0], ![1, 0, 1, 0, 1, 0, 1], ![1, 0, 1, 1, 0, 1, 0], ![1, 1, 0, 0, 1, 1, 0], ![1, 1, 0, 1, 0, 0, 1], ![1, 1, 1, 0, 0, 0, 0], ![1, 1, 1, 1, 1, 1, 1]} : Finset (Fin 7 → Fin 2)), by decide +kernel, by decide +kernel⟩ ⟨3, by norm_num⟩
