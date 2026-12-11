-- Prove2me | solution 1 for NevoPeevaHallEngine.complement_adj_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:55:52.462417+00:00
-- url     : https://prove2.me/submissions/e9654ae8-919e-468a-8a17-7db8ae15f769

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P

open NevoPeevaHallEngine

theorem anyFin_true_iff : ∀ (n : Nat) (p : Fin n → Bool), anyFin n p = true ↔ ∃ i, p i = true := by
  intro n
  induction n with
  | zero => intro p; simp [anyFin]
  | succ k ih =>
    intro p
    simp only [anyFin, Bool.or_eq_true]
    rw [ih]
    constructor
    · rintro (h | ⟨i, hi⟩)
      · exact ⟨_, h⟩
      · exact ⟨⟨i.val, by omega⟩, hi⟩
    · rintro ⟨i, hi⟩
      by_cases h : i.val = k
      · left; have : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext h
        subst this; exact hi
      · right; exact ⟨⟨i.val, by omega⟩, hi⟩

theorem nb_true {n : Nat} (G : SimpleGraph n) (X : Fin n → Bool) (v : Fin n) :
    neighbor G X v = true ↔ ∃ u : Fin n, X u = true ∧ G.adj u v = true := by
  unfold neighbor; rw [anyFin_true_iff]; simp

theorem finSum_zero' : ∀ k : Nat, finSum k (fun _ => (0:Int)) = 0 := by
  intro k; induction k with
  | zero => rfl
  | succ k ih => simp only [finSum]; simpa using ih

theorem solution {n : Nat} (G : SimpleGraph n) {u v : Fin n} (h : u ≠ v) :
    (complement G).adj u v = !(G.adj u v) := by
  have : (u == v) = false := beq_false_of_ne h
  simp [complement, this]
