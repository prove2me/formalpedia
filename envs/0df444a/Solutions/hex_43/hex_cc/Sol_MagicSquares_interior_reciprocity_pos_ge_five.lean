-- Prove2me | solution 1 for MagicSquares.interior_reciprocity_pos_ge_five
-- status  : ACCEPTED   (prove)
-- author  : @Yuxuan Xu
-- created : 2026-12-13T12:35:12.607841+00:00
-- url     : https://prove2.me/submissions/b2a23294-37ab-4570-9b8c-647726ffab80

import Mathlib
import Definitions.hex_be.hex_2f.Def_MagicSquares
import Definitions.hex_f5.hex_9f.Def_MagicSquares_positiveInteriorCount
import Theorems.hex_32.hex_ea.Thm_MagicSquares_semi_magic_reciprocity
import Theorems.hex_c1.hex_93.Thm_MagicSquares_positive_shift_count

/-!
# Reciprocity for the positive interior count, large shifts (target
`interior_reciprocity_pos_ge_five`)

For `s ≥ n` we write `s = n + u`, shift the interior count back to the
semi-magic count (`positive_shift_count`), and apply the Proved global
reciprocity lemma at `u`.
-/

open MagicSquares

set_option autoImplicit false

namespace MagicSquares

/-- The functional equation at `-(n+u)` with the negative cast and the sign
parity normalised. -/
theorem eval_neg_nat_add_interior_pos_ge_five (n : ℕ) (hn : 1 ≤ n) (p : Polynomial ℚ)
    (hp : ∀ t : ℕ, p.eval (t : ℚ) = (semiMagicCount n t : ℚ)) (u : ℕ) :
    p.eval (-(((n + u : ℕ)) : ℚ)) = (-1 : ℚ) ^ ((n - 1) ^ 2) * p.eval ((u : ℚ)) := by
  have hrec := semi_magic_reciprocity n hn p hp (u : ℤ)
  have hcast : (((-(n : ℤ) - (u : ℤ) : ℤ)) : ℚ) = -(((n + u : ℕ)) : ℚ) := by
    push_cast
    ring
  have harg : ((u : ℤ) : ℚ) = ((u : ℕ) : ℚ) := by push_cast; ring
  rw [hcast, harg] at hrec
  have hpar : (-1 : ℚ) ^ ((n - 1) ^ 2) = (-1 : ℚ) ^ (n - 1) := by
    rw [pow_two, pow_mul]
    rcases Nat.even_or_odd (n - 1) with h | h
    · simp [h.neg_one_pow]
    · simp [h.neg_one_pow]
  rw [hpar]
  exact hrec

end MagicSquares

theorem solution (n : Nat) (hn : 5 <= n) (p : Polynomial Rat)
    (hp : forall t : Nat, p.eval (t : Rat) = (semiMagicCount n t : Rat)) :
    forall s : Nat, n <= s -> p.eval (-(s : Rat)) = (-1 : Rat) ^ ((n - 1) ^ 2) * (positiveInteriorCount n s : Rat) := by
  intro s hs
  have hn1 : 1 ≤ n := by omega
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hs
  have hcount : positiveInteriorCount n (n + u) = semiMagicCount n u := by
    rw [positive_shift_count n (n + u) hn1 (Nat.le_add_right n u), Nat.add_sub_cancel_left]
  rw [hcount, ← hp u]
  exact MagicSquares.eval_neg_nat_add_interior_pos_ge_five n hn1 p hp u
