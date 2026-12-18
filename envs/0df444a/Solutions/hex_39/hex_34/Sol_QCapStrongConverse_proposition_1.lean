-- Prove2me | solution 1 for QCapStrongConverse.proposition_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T12:08:39.751584+00:00
-- url     : https://prove2.me/submissions/d8b98170-e930-4287-977b-9f473c154315
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_19.hex_db.Def_QCapStrongConverse_Basic
import Definitions.hex_f4.hex_e0.Def_QCapStrongConverse_Channels
import Definitions.hex_5d.hex_d2.Def_QCapStrongConverse_Codes
import Theorems.hex_42.hex_a6.Thm_QCapStrongConverse_eq_5
import Theorems.hex_ce.hex_e7.Thm_QCapStrongConverse_eq_6_7

open Matrix Filter
open scoped ComplexOrder Kronecker Topology

open QCapStrongConverse

theorem solution {A B E : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E]
    (U : Matrix (B × E) A ℂ) (hU : IsIsometry U) (α : ℝ) (hα : 1 < α) (n : ℕ) (hn : 1 ≤ n)
    (M : ℕ) (hM : 1 ≤ M)
    (ρ : Matrix (Fin M × (Fin n → A)) (Fin M × (Fin n → A)) ℂ) (hρ : IsDensity ρ)
    (D : KrausChannel (Fin n → B) (Fin M)) :
    egFidelity U n M ρ D ≤
      (2 : ℝ) ^ (-(n : ℝ) * ((α - 1) / α) * (Real.logb 2 M / n - Qalpha U α)) := by
  -- one-shot bound, Eq. (5)
  have h5 := QCapStrongConverse.eq_5 U hU n hn M hM ρ hρ D α hα
  -- regularization bound, Eq. (7): `Q^{(1)}_α(𝒩^{⊗n}) ≤ n Q_α(𝒩)`
  have h7 : Q1alpha (tensorPow U n) α ≤ n * Qalpha U α :=
    (QCapStrongConverse.eq_6_7 U hU α hα).2.2 n hn
  have hs : 0 < (α - 1) / α := div_pos (by linarith) (by linarith)
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  refine le_trans h5 ?_
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
  have key : -(n : ℝ) * ((α - 1) / α) * (Real.logb 2 M / n - Qalpha U α) =
      -((α - 1) / α) * (Real.logb 2 M - n * Qalpha U α) := by
    field_simp
  rw [key]
  have := mul_le_mul_of_nonneg_left h7 hs.le
  nlinarith
