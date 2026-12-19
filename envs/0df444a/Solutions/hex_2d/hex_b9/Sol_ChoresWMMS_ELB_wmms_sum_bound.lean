-- Prove2me | solution 1 for ChoresWMMS.ELB.wmms_sum_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:03:56.120741+00:00
-- url     : https://prove2.me/submissions/525c1222-54fd-4c4f-8024-ebc52961b22c

import Theorems.hex_6e.hex_7a.Thm_ChoresWMMS_ELB_wmms_bounds

open Finset ChoresWMMS ChoresWMMS.ELB

theorem solution (t : ℕ) (ht : 4 ≤ t) (K : ℕ) [NeZero K] :
    ∑ x : Node K, WMMS (inst t K) x ≤ ((t : ℝ) + K - 1) / q t := by
  have hq : 0 < q t := by
    unfold q g; positivity
  set B : ℕ → ℝ := fun a => if a = 0 then (t : ℝ) / q t else 1 / (q t * 2 ^ a) with hB
  have h1 : ∑ x : Node K, WMMS (inst t K) x ≤ ∑ x : Node K, B x.1 :=
    sum_le_sum (fun x _ => wmms_bounds t ht K x)
  have h2 : ∑ x : Node K, B x.1 = ∑ a ∈ range K, (2:ℝ) ^ a * B a := by
    rw [Fintype.sum_sigma]
    have : ∀ a : Fin K, (∑ _p : Fin (2 ^ (a : ℕ)), B a) = (2:ℝ) ^ (a : ℕ) * B a := by
      intro a; rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    rw [Fintype.sum_congr _ _ this, Fin.sum_univ_eq_sum_range (fun a => (2:ℝ) ^ a * B a)]
  have h3 : ∀ a, (2:ℝ) ^ a * B a = if a = 0 then (t : ℝ) / q t else 1 / q t := by
    intro a
    simp only [hB]
    split_ifs with h
    · subst h; simp
    · field_simp
  have hK : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr (NeZero.ne K)
  have h4 : ∑ a ∈ range K, (2:ℝ) ^ a * B a = ((t : ℝ) + K - 1) / q t := by
    simp only [h3]
    obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
    rw [sum_range_succ']
    simp only [Nat.succ_ne_zero, if_false, if_true, sum_const, card_range, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  linarith
