-- Prove2me | solution 1 for AirrW2CliffordJump.one_in_pauli
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-18T18:54:23.226717+00:00
-- url     : https://prove2.me/submissions/493ec54d-2892-4c51-a28d-4c23d5bf2dbc

import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Definitions.hex_29.hex_9c.Def_AirrW2CliffordJump

open Matrix
open AirrW2CliffordJump

theorem solution (n : ℕ) : IsPauli n (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) := by
  have hI : ∀ a b : Fin 2, pauli1 0 a b = if a = b then 1 else 0 := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [pauli1]
  refine ⟨1, fun _ => 0, Or.inl rfl, ?_⟩
  ext r c
  simp only [one_smul, pauliTensor, Matrix.of_apply, Matrix.one_apply, hI]
  by_cases hrc : r = c
  · subst hrc
    simp
  · simp only [hrc, ↓reduceIte]
    have hne : r.val ≠ c.val := fun h => hrc (Fin.ext h)
    have hex : ∃ j : Fin n, (r.val / 2 ^ j.val) % 2 ≠ (c.val / 2 ^ j.val) % 2 := by
      by_contra hall
      apply hne
      apply Nat.eq_of_testBit_eq
      intro k
      by_cases hk : k < n
      · have hbit : (r.val / 2 ^ k) % 2 = (c.val / 2 ^ k) % 2 := by
          by_contra hne_bit
          exact hall ⟨⟨k, hk⟩, hne_bit⟩
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two, hbit]
      · have hrk : r.val < 2 ^ k := lt_of_lt_of_le r.isLt (Nat.pow_le_pow_right (by decide) (by omega))
        have hck : c.val < 2 ^ k := lt_of_lt_of_le c.isLt (Nat.pow_le_pow_right (by decide) (by omega))
        simp [Nat.testBit_lt_two_pow hrk, Nat.testBit_lt_two_pow hck]
    rcases hex with ⟨j, hj⟩
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    have hne_fin : (⟨(r.val / 2 ^ j.val) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) ≠
        ⟨(c.val / 2 ^ j.val) % 2, Nat.mod_lt _ (by decide)⟩ := by
      intro heq
      exact hj (congrArg Fin.val heq)
    simp [hne_fin]
