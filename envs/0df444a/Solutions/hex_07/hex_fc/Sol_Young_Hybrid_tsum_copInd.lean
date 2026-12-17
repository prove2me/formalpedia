-- Prove2me | solution 1 for Young.Hybrid.tsum_copInd
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:27:56.484215+00:00
-- url     : https://prove2.me/submissions/28c0b1c0-d4c5-487f-aa61-f7c3eeb7dff6

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_64.hex_88.Def_Young_Hybrid_ElemMellin
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

/-!
# The sum over `g` on the elementary side (Theorem 1.5, stage D)

For `m ≥ 1`, `X > 0` and `0 < ε < 1/2`:
`Σ_{g ≥ 1, (g, m) = 1} w(g²/X) = w̃(1/2) X^{1/2} ∏_{p | m}(1 - 1/p) / 2
  + (1/2π) ∫ w̃(ε + it) X^{ε+it} L(2(ε + it), χ₀) dt` (`gsum_mellin`),

with `χ₀` the trivial character mod `m`, so `L(2s, χ₀) = ζ(2s) ∏_{p | m}(1 - p^{-2s})`.
Mellin inversion (`lgw_sum_inversion`) on `Re s = 1`, then `gauss_shift` past the pole at
`s = 1/2`, using that `(s - 1) L(s, χ₀)` is entire (`LFunctionTrivChar₁`).
-/

open Complex MeasureTheory

namespace Young.Hybrid





theorem sq_cpow_eq (n : ℕ) (w : ℂ) :
    ((((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) ^ (-w) = 1 / ((n + 1 : ℕ) : ℂ) ^ (2 * w) := by
  have e1 : ((((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) = ((n + 1 : ℕ) : ℂ) * ((n + 1 : ℕ) : ℂ) := by
    push_cast; ring
  rw [e1, natCast_mul_natCast_cpow, show (2 : ℂ) * w = ((2 : ℕ) : ℂ) * w by norm_num,
    cpow_nat_mul, cpow_neg, one_div]
  ring





end Young.Hybrid



open Complex MeasureTheory
open Young
open Young.Hybrid

/-- The Dirichlet series of `copInd` at `2w` is `L(2w, χ₀)`. -/
theorem solution (m : ℕ) [NeZero m] {w : ℂ} (hw : 1 / 2 < w.re) :
    ∑' n : ℕ, copInd m n * ((((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) ^ (-w) =
      DirichletCharacter.LFunctionTrivChar m (2 * w) := by
  have h2 : 1 < (2 * w).re := by simp; linarith
  rw [DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_eq_LSeries _ h2,
    LSeries]
  have hs : LSeriesSummable (fun n ↦ (1 : DirichletCharacter ℂ m) n) (2 * w) :=
    ZMod.LSeriesSummable_of_one_lt_re _ h2
  rw [tsum_eq_zero_add' ((summable_nat_add_iff 1).2 hs), LSeries.term_zero, zero_add]
  refine tsum_congr fun n ↦ ?_
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), sq_cpow_eq, copInd]
  by_cases h : Nat.Coprime (n + 1) m
  · have hu : IsUnit (((n + 1 : ℕ) : ZMod m)) := (ZMod.isUnit_iff_coprime _ _).2 h
    rw [if_pos h, MulChar.one_apply hu]; push_cast; ring
  · have hu : ¬ IsUnit (((n + 1 : ℕ) : ZMod m)) := fun hu ↦ h ((ZMod.isUnit_iff_coprime _ _).1 hu)
    rw [if_neg h, MulChar.map_nonunit _ hu]; push_cast; ring
