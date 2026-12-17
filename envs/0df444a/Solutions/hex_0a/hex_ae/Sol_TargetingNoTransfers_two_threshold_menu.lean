-- Prove2me | solution 1 for TargetingNoTransfers.two_threshold_menu
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:46:25.867117+00:00
-- url     : https://prove2.me/submissions/784542df-4720-4006-9bda-4193c57d9c28

import Definitions.hex_80.hex_a4.Def_TargetingNoTransfers_TwoGoods
open TargetingNoTransfers

private lemma scores (z : ℝ) (θ : Pt 2) (hθ : θ ∈ simplex 2) :
    dot θ (thresholdRule z θ) = max (θ 0 * z) (θ 1 * (1-z)) := by
  have h := hθ.2
  rw [Fin.sum_univ_two] at h
  by_cases hz : θ 1 < z
  · rw [thresholdRule, if_pos hz, max_eq_left (by nlinarith [show (θ 0 + θ 1)*z = z by rw [h, one_mul]] : θ 1 * (1-z) ≤ θ 0 * z)]
    simp [dot, Fin.sum_univ_two, mk]
  · rw [thresholdRule, if_neg hz, max_eq_right (by nlinarith [show (θ 0 + θ 1)*z = z by rw [h, one_mul]] : θ 0 * z ≤ θ 1 * (1-z))]
    simp [dot, Fin.sum_univ_two, mk]

theorem solution (a b ma mb : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hma : 0 < ma) (hmb : 0 < mb) (θ : Pt 2) (hθ : θ ∈ simplex 2) :
    let x := ma • thresholdRule a θ + mb • thresholdRule b θ
    let S := menu3 (ma * a + mb * b) (ma * (1-a) + mb * (1-b)) (mb*b) (ma*(1-a))
    x ∈ S ∧ ∀ y ∈ S, dot θ y ≤ dot θ x := by
  dsimp only
  constructor
  · by_cases ht : θ 1 < a
    · have ht' := ht.trans hab
      apply Or.inl
      ext i; fin_cases i <;> simp [thresholdRule, ht, ht', mk]
    · by_cases ht' : θ 1 < b
      · apply Or.inr; apply Or.inr
        ext i; fin_cases i <;> simp [thresholdRule, ht, ht', mk]
      · apply Or.inr; apply Or.inl
        ext i; fin_cases i <;> simp [thresholdRule, ht, ht', mk]
  · have lin : dot θ (ma • thresholdRule a θ + mb • thresholdRule b θ) =
          ma * dot θ (thresholdRule a θ) + mb * dot θ (thresholdRule b θ) := by
        simp [dot, Fin.sum_univ_two]; ring
    rw [lin, scores a θ hθ, scores b θ hθ]
    intro y hy
    have aL := mul_le_mul_of_nonneg_left (le_max_left (θ 0*a) (θ 1*(1-a))) hma.le
    have aR := mul_le_mul_of_nonneg_left (le_max_right (θ 0*a) (θ 1*(1-a))) hma.le
    have bL := mul_le_mul_of_nonneg_left (le_max_left (θ 0*b) (θ 1*(1-b))) hmb.le
    have bR := mul_le_mul_of_nonneg_left (le_max_right (θ 0*b) (θ 1*(1-b))) hmb.le
    rcases hy with rfl | rfl | hy
    all_goals try obtain rfl := Set.mem_singleton_iff.mp hy
    all_goals simp [dot, Fin.sum_univ_two, mk]; linarith
