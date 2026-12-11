-- Prove2me | solution 2 for NevoPeevaHallEngine.neighbor_eq_false_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:55:50.849344+00:00
-- url     : https://prove2.me/submissions/cc2ecf29-1f22-49c0-bb7b-cffcc4db2cab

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

theorem solution {n : Nat} (G : SimpleGraph n) (X : Fin n → Bool) (v : Fin n) :
    neighbor G X v = false ↔ ∀ u : Fin n, X u = true → G.adj u v = false := by
  constructor
  · intro h u hu
    cases h1 : G.adj u v
    · rfl
    · have h2 := (nb_true G X v).2 ⟨u, hu, h1⟩
      rw [h] at h2; exact absurd h2 (by decide)
  · intro h
    cases h3 : neighbor G X v
    · rfl
    · obtain ⟨u, hu, ha⟩ := (nb_true G X v).1 h3
      rw [h u hu] at ha; exact absurd ha (by decide)
