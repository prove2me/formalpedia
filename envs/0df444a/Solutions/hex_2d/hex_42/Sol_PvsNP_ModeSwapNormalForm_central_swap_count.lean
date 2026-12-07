-- Prove2me | solution 1 for PvsNP.ModeSwapNormalForm.central_swap_count
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-06T10:36:24.334713+00:00
-- url     : https://prove2.me/submissions/207c28eb-ff22-453c-b5c5-0c824d6cae99

import Mathlib

set_option autoImplicit false

namespace PvsNP.ModeSwapNormalForm

def inversions : List Bool → ℕ
  | [] => 0
  | false :: tail => inversions tail
  | true :: tail => inversions tail + tail.count false

private theorem swap_power {R : Type} [Monoid R] (a b correction : R)
    (swap : b*a = a*b*correction) (commute : Commute correction a) (n : ℕ) :
    b*a^n = a^n*b*correction^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      b*a^(n+1) = (b*a^n)*a := by rw [pow_succ, mul_assoc]
      _ = (a^n*b)*(correction^n*a) := by rw [ih, mul_assoc]
      _ = a^n*(b*a)*correction^n := by
        rw [(commute.pow_left n).eq]
        simp only [mul_assoc]
      _ = a^(n+1)*b*correction^(n+1) := by
        rw [swap, pow_succ, pow_succ']
        simp only [mul_assoc]

/-- A central swap factor records exactly the inversions of the two mode
types, without retaining their chronological word. -/
theorem pair_normal_form {R : Type} [Monoid R] (a b correction : R)
    (swap : b*a = a*b*correction) (commute_a : Commute correction a)
    (commute_b : Commute correction b) (word : List Bool) :
    (word.map (fun digit => if digit then b else a)).prod =
      a^(word.count false) * b^(word.count true) * correction^(inversions word) := by
  induction word with
  | nil => simp [inversions]
  | cons digit tail ih =>
    cases digit
    · simp [ih, inversions, pow_succ', mul_assoc]
    · simp [ih, inversions]
      let n := tail.count false
      let m := tail.count true
      let k := inversions tail
      change b*(a^n*b^m*correction^k) = a^n*b^(m+1)*correction^(k+n)
      calc
        b*(a^n*b^m*correction^k) = (b*a^n)*b^m*correction^k := by simp only [mul_assoc]
        _ = (a^n*b)*(correction^n*b^m)*correction^k := by
          rw [swap_power a b correction swap commute_a n]
          simp only [mul_assoc]
        _ = a^n*b^(m+1)*correction^(k+n) := by
          rw [((commute_b.pow_left n).pow_right m).eq, pow_succ']
          rw [Nat.add_comm k n, pow_add]
          simp only [mul_assoc]

theorem inversions_append (left right : List Bool) :
    inversions (left ++ right) =
      inversions left + inversions right + left.count true * right.count false := by
  induction left with
  | nil => simp [inversions]
  | cons head rest ih =>
    cases head with
    | false => simp [inversions, ih]
    | true => simp [inversions, ih, Nat.add_mul]; omega

#print axioms pair_normal_form
#print axioms inversions_append

end PvsNP.ModeSwapNormalForm

open PvsNP.ModeSwapNormalForm

theorem solution {R : Type} [Monoid R] (a b correction : R)
    (swap : b*a = a*b*correction) (commute_a : Commute correction a)
    (commute_b : Commute correction b) (word : List Bool) :
    let counts := word.foldr (fun bit (acc : ℕ × ℕ) =>
      if bit then (acc.1+acc.2, acc.2) else (acc.1, acc.2+1)) (0, 0)
    (word.map (fun bit => if bit then b else a)).prod =
      a^(word.count false) * b^(word.count true) * correction^counts.1 := by
  let step := fun (bit : Bool) (acc : ℕ × ℕ) =>
      if bit then (acc.1+acc.2, acc.2) else (acc.1, acc.2+1)
  have tally (w : List Bool) : w.foldr step (0, 0) = (inversions w, w.count false) := by
    induction w with
    | nil => rfl
    | cons head tail ih =>
      cases head <;> simp [step, List.foldr_cons, ih, inversions]
  change _ = a^(word.count false) * b^(word.count true) * correction^(word.foldr step (0, 0)).1
  rw [tally]
  exact pair_normal_form a b correction swap commute_a commute_b word
