-- Prove2me | solution 1 for NevoPeevaHallEngine.finSum_indicator_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:55:53.412336+00:00
-- url     : https://prove2.me/submissions/bbcb36de-c5d0-4844-ada9-ef8e9dbb964d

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

theorem solution :
    ∀ (n : Nat) (v0 : Fin n) (w : Int),
      finSum n (fun v => cond (v == v0) w 0) = w := by
  intro n
  induction n with
  | zero => intro v0; exact v0.elim0
  | succ k ih =>
    intro v0 w
    simp only [finSum]
    by_cases h : v0.val = k
    · have e1 : v0 = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext h
      subst e1
      have : ∀ i : Fin k, ((⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k+1)) == ⟨k, Nat.lt_succ_self k⟩) = false := by
        intro i; apply beq_false_of_ne; intro hh; have := congrArg Fin.val hh; simp at this; omega
      simp only [this, beq_self_eq_true]
      have h0 := finSum_zero' k
      have h1 : (fun i : Fin k => (0:Int)) = (fun i : Fin k => (0:Int)) := rfl
      simp only [Bool.false_eq_true, cond_false, cond_true]
      rw [h0]; simp
    · have e1 : ((⟨k, Nat.lt_succ_self k⟩ : Fin (k+1)) == v0) = false := by
        apply beq_false_of_ne; intro hh; have := congrArg Fin.val hh; simp at this; omega
      have e2 : ∃ v1 : Fin k, v0 = ⟨v1.val, Nat.lt_succ_of_lt v1.isLt⟩ := ⟨⟨v0.val, by omega⟩, Fin.ext rfl⟩
      obtain ⟨v1, rfl⟩ := e2
      have := ih v1 w
      have e3 : ∀ i : Fin k, ((⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k+1)) == ⟨v1.val, Nat.lt_succ_of_lt v1.isLt⟩) = (i == v1) := by
        intro i; by_cases hh : i = v1
        · subst hh; simp
        · have : (i == v1) = false := beq_false_of_ne hh
          rw [this]; apply beq_false_of_ne; intro h2; exact hh (Fin.ext (Fin.mk.inj h2))
      simp only [e1, e3]
      simpa using this
