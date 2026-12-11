-- Prove2me | solution 1 for NevoPeevaHallEngine.indepMeet_isIndep
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:55:51.675367+00:00
-- url     : https://prove2.me/submissions/29285fa5-09ff-478b-a97d-8ea5fa93cd08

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

theorem solution {n : Nat} (G : SimpleGraph n) (X Y : Fin n → Bool)
    (hX : IsIndep G X) : IsIndep G (indepMeet X Y) := by
  intro u v hu hv
  simp [indepMeet] at hu hv
  exact hX u v hu.1 hv.1
