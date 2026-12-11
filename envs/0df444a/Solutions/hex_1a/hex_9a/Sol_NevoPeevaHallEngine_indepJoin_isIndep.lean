-- Prove2me | solution 1 for NevoPeevaHallEngine.indepJoin_isIndep
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:57:05.647979+00:00
-- url     : https://prove2.me/submissions/79b39a6c-eebe-4b27-a8e5-fef9e861416c

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P
open NevoPeevaHallEngine
theorem neighbor_iff {n : Nat} (G : SimpleGraph n) (X : Fin n → Bool) (v : Fin n) :
    neighbor G X v = true ↔ ∃ u, X u = true ∧ G.adj u v = true := by
  unfold neighbor
  have : ∀ (m : Nat) (p : Fin m → Bool), anyFin m p = true ↔ ∃ i, p i = true := by
    intro m
    induction m with
    | zero => intro p; simp [anyFin]
    | succ k ih =>
      intro p
      simp only [anyFin, Bool.or_eq_true]
      rw [ih]
      constructor
      · rintro (h | ⟨i, hi⟩)
        · exact ⟨⟨k, Nat.lt_succ_self k⟩, h⟩
        · exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi⟩
      · rintro ⟨i, hi⟩
        by_cases h : i.val = k
        · left; have : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext h
          rw [← this]; exact hi
        · right; exact ⟨⟨i.val, by omega⟩, hi⟩
  rw [this]; simp

theorem solution {n : Nat} (G : SimpleGraph n) (X Y : Fin n → Bool)
    (hX : IsIndep G X) (hY : IsIndep G Y) : IsIndep G (indepJoin G X Y) := by
  intro u v hu hv
  cases hadj : G.adj u v with
  | false => rfl
  | true =>
    have hadj' : G.adj v u = true := by rw [G.symm]; exact hadj
    simp only [indepJoin, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hu hv
    rcases hu with ⟨hxu, hnu⟩ | ⟨hyu, hnu⟩ <;> rcases hv with ⟨hxv, hnv⟩ | ⟨hyv, hnv⟩
    · rw [hX u v hxu hxv] at hadj; exact absurd hadj (by simp)
    · have : neighbor G Y u = true := (neighbor_iff G Y u).2 ⟨v, hyv, hadj'⟩
      rw [this] at hnu; exact absurd hnu (by simp)
    · have : neighbor G X u = true := (neighbor_iff G X u).2 ⟨v, hxv, hadj'⟩
      rw [this] at hnu; exact absurd hnu (by simp)
    · rw [hY u v hyu hyv] at hadj; exact absurd hadj (by simp)
