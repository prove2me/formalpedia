-- Prove2me | solution 1 for ModPHammingCapacity.barLambdaMinP3_le_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T22:36:52.264711+00:00
-- url     : https://prove2.me/submissions/3c8d2211-c5fc-44a7-8487-505c69d17c39

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH

open ModPHammingCapacity

theorem aux_prop (n : Nat) : ∀ j : Nat,
    (∃ k, 1 ≤ k ∧ k ≤ j + 1 ∧ barLambdaMinAux n (j + 1) = barLambdaP3 n k) ∧
    ∀ k, 1 ≤ k → k ≤ j + 1 → barLambdaMinAux n (j + 1) ≤ barLambdaP3 n k := by
  intro j
  induction j with
  | zero =>
    refine ⟨⟨1, Nat.le_refl _, Nat.le_refl _, rfl⟩, ?_⟩
    intro k h1 h2
    have : k = 1 := by omega
    subst this
    exact Int.le_refl _
  | succ j ih =>
    obtain ⟨⟨k0, a1, a2, a3⟩, hb⟩ := ih
    have e : barLambdaMinAux n (j + 1 + 1) = intMin (barLambdaMinAux n (j + 1)) (barLambdaP3 n (j + 1 + 1)) := rfl
    rw [e]
    unfold intMin
    by_cases h : barLambdaMinAux n (j + 1) ≤ barLambdaP3 n (j + 1 + 1)
    · rw [if_pos h]
      refine ⟨⟨k0, a1, by omega, a3⟩, ?_⟩
      intro k h1 h2
      by_cases hk : k ≤ j + 1
      · exact hb k h1 hk
      · have : k = j + 1 + 1 := by omega
        subst this; exact h
    · rw [if_neg h]
      refine ⟨⟨j + 1 + 1, by omega, Nat.le_refl _, rfl⟩, ?_⟩
      intro k h1 h2
      by_cases hk : k ≤ j + 1
      · have := hb k h1 hk; omega
      · have : k = j + 1 + 1 := by omega
        subst this; exact Int.le_refl _

theorem inv6 (n : Nat) :
    ∃ a b : Int, zwPow (1, 1) n = (a, b) ∧
      ((n % 6 = 0 ∧ a = 1 ∧ b = 0) ∨ (n % 6 = 1 ∧ a = 1 ∧ b = 1) ∨
       (n % 6 = 2 ∧ a = 0 ∧ b = 1) ∨ (n % 6 = 3 ∧ a = -1 ∧ b = 0) ∨
       (n % 6 = 4 ∧ a = -1 ∧ b = -1) ∨ (n % 6 = 5 ∧ a = 0 ∧ b = -1)) := by
  induction n with
  | zero => exact ⟨1, 0, by simp [zwPow], Or.inl ⟨rfl, rfl, rfl⟩⟩
  | succ k ih =>
    obtain ⟨a, b, h, hc⟩ := ih
    refine ⟨a - b, a, ?_, ?_⟩
    · simp only [zwPow, h, zwMul]; congr 1 <;> omega
    · rcases hc with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
        subst h1 h2 <;> omega

theorem lamk (n k : Nat) (a b : Int) (hz : zwPow (1, 1) (n - k) = (a, b)) (C : Int × Int)
    (hC : zwPow (1, -1) k = C) :
    barLambdaP3 n k = -(2 * (a * C.1 - b * C.2) - (a * C.2 + b * C.1 - b * C.2)) / 3 := by
  unfold barLambdaP3
  rw [hz, hC]
  simp only [zwMul, zwTrace]

theorem solution (n : Nat) (hn : 3 ≤ n) :
    barLambdaMinP3 n ≤ -1 := by
  obtain ⟨j, hj⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  obtain ⟨_, hb⟩ := aux_prop n j
  have hm : barLambdaMinP3 n = barLambdaMinAux n (j + 1) := by
    unfold barLambdaMinP3; rw [← hj]
  have key : ∀ k, 1 ≤ k → k ≤ n → barLambdaMinP3 n ≤ barLambdaP3 n k := by
    intro k h1 h2; rw [hm]; exact hb k h1 (by omega)
  have c1 : zwPow (1, -1) 1 = (1, -1) := by decide
  have c2 : zwPow (1, -1) 2 = (0, -3) := by decide
  have c3 : zwPow (1, -1) 3 = (-3, -6) := by decide
  have c4 : zwPow (1, -1) 4 = (-9, -9) := by decide
  have r : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases r with r | r | r | r | r | r
  · obtain ⟨a, b, hz, hc⟩ := inv6 (n - 4)
    have := key 4 (by omega) (by omega)
    rw [lamk n 4 a b hz _ c4] at this
    simp only at this; omega
  · obtain ⟨a, b, hz, hc⟩ := inv6 (n - 1)
    have := key 1 (by omega) (by omega)
    rw [lamk n 1 a b hz _ c1] at this
    simp only at this; omega
  · obtain ⟨a, b, hz, hc⟩ := inv6 (n - 1)
    have := key 1 (by omega) (by omega)
    rw [lamk n 1 a b hz _ c1] at this
    simp only at this; omega
  · obtain ⟨a, b, hz, hc⟩ := inv6 (n - 2)
    have := key 2 (by omega) (by omega)
    rw [lamk n 2 a b hz _ c2] at this
    simp only at this; omega
  · obtain ⟨a, b, hz, hc⟩ := inv6 (n - 2)
    have := key 2 (by omega) (by omega)
    rw [lamk n 2 a b hz _ c2] at this
    simp only at this; omega
  · obtain ⟨a, b, hz, hc⟩ := inv6 (n - 3)
    have := key 3 (by omega) (by omega)
    rw [lamk n 3 a b hz _ c3] at this
    simp only at this; omega
