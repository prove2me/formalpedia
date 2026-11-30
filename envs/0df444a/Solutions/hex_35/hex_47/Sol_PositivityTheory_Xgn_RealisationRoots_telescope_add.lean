-- Prove2me | solution 1 for PositivityTheory.Xgn.RealisationRoots.telescope_add
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T11:58:20.865676+00:00
-- url     : https://prove2.me/submissions/3600df82-1f7b-4368-a02c-71144ead2f87

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators

set_option autoImplicit false

theorem solution {G : Type} [AddCommMonoid G] {N : ℕ} (x y : Fin N → G)
    (h : ∀ i : Fin N, x i + y i = if h : 0 < (i : ℕ) then y ⟨i - 1, by omega⟩ else 0)
    (i₀ : Fin N) (hi : (i₀ : ℕ) + 1 = N) : (∑ i, x i) + y i₀ = 0 := by
  revert x y h i₀ hi
  induction N with
  | zero =>
      intro x y h i₀ hi
      exact Fin.elim0 i₀
  | succ n ih =>
      intro x y h i₀ hi
      have hl : i₀ = Fin.last n := by
        apply Fin.ext
        change (i₀ : ℕ) = n
        omega
      subst i₀
      calc
        (∑ i, x i) + y (Fin.last n) =
            (∑ j : Fin n, x j.castSucc) + (x (Fin.last n) + y (Fin.last n)) := by
          rw [Fin.sum_univ_castSucc]
          ac_rfl
        _ = 0 := by
          rw [h (Fin.last n)]
          cases n with
          | zero => simp [Fin.last]
          | succ m =>
              simpa [Fin.last, Nat.zero_lt_succ] using
                ih (fun j => x j.castSucc) (fun j => y j.castSucc)
                  (fun j => h j.castSucc) (Fin.last m) rfl
