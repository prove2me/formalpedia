-- Prove2me | solution 1 for DiazModulus.sq_le_degreeLT_of_le_degreeLT
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-12-09T13:32:32.403476+00:00
-- url     : https://prove2.me/submissions/04e69cb3-b0a4-4761-8d15-4f7de7767361

import Mathlib

open Polynomial

namespace DiazModulus

/-- `F ⊆ P_m ⇒ F² ⊆ P_{2m}`. -/
theorem sq_le_degreeLT_of_le_degreeLT {k : Type*} [Field k] (m : ℕ) (F : Submodule k k[X]) (hF : F ≤ degreeLT k (m + 1)) :
    F * F ≤ degreeLT k (2 * m + 1) := by
  rw [Submodule.mul_le]
  intro p hp q hq
  have hp' := mem_degreeLT.mp (hF hp)
  have hq' := mem_degreeLT.mp (hF hq)
  rw [mem_degreeLT]
  by_cases h0 : p = 0
  · rw [h0, zero_mul, degree_zero]; exact WithBot.bot_lt_coe _
  by_cases h1 : q = 0
  · rw [h1, mul_zero, degree_zero]; exact WithBot.bot_lt_coe _
  rw [degree_eq_natDegree h0] at hp'
  rw [degree_eq_natDegree h1] at hq'
  have := natDegree_mul_le (p := p) (q := q)
  have hp2 : p.natDegree ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast hp')
  have hq2 : q.natDegree ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast hq')
  calc (p * q).degree ≤ ((p * q).natDegree : WithBot ℕ) := degree_le_natDegree
    _ < ((2 * m + 1 : ℕ) : WithBot ℕ) := by exact_mod_cast (by omega)

end DiazModulus

open Polynomial in
open DiazModulus in
theorem solution {k : Type*} [Field k] (m : ℕ) (F : Submodule k k[X]) (hF : F ≤ degreeLT k (m + 1)) :
    F * F ≤ degreeLT k (2 * m + 1) :=
  DiazModulus.sq_le_degreeLT_of_le_degreeLT m F hF
