-- Prove2me | solution 1 for Sublemma.MSE.mse_3268475
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T20:58:44.3256+00:00
-- url     : https://prove2.me/submissions/007962c4-7b24-4a67-8a6a-7e85cdbe01f7

import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Definitions.hex_3f.hex_a1.Def_Sublemma_Defs_mse_3268475

set_option autoImplicit false

open Sublemma.Defs.mse_3268475
open Problem

theorem s1_key : ∀ (es : List ℕ) (n m : ℕ), follows es n m →
    2 ^ es.sum * m = 3 ^ es.length * n + correction es := by
  intro es
  induction es with
  | nil => intro n m h; simp [follows] at h; simp [h, correction]
  | cons e es ih =>
    intro n m h
    obtain ⟨n', hn', hf⟩ := h
    have := ih n' m hf
    simp only [List.sum_cons, List.length_cons, correction, pow_add, pow_succ]
    calc 2 ^ e * 2 ^ es.sum * m = 2 ^ e * (2 ^ es.sum * m) := by ring
      _ = 2 ^ e * (3 ^ es.length * n' + correction es) := by rw [this]
      _ = 3 ^ es.length * (2 ^ e * n') + 2 ^ e * correction es := by ring
      _ = _ := by rw [hn']; ring

theorem solution : ∀ (exponents : List ℕ) (n m : ℕ) (h : follows exponents n m),
    2^exponents.sum*m = 3^exponents.length*n+correction exponents ∧
    2^exponents.sum*m ≡ correction exponents [MOD n] := by
  intro es n m h
  have h1 := s1_key es n m h
  refine ⟨h1, ?_⟩
  rw [h1]
  show (3 ^ es.length * n + correction es) % n = correction es % n
  rw [mul_comm]
  exact Nat.mul_add_mod _ _ _
