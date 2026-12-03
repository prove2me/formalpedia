-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.numeric_bound_two_a_le_b1
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:26:10.013572+00:00
-- url     : https://prove2.me/submissions/b525fa26-9282-4ede-836f-e449d9a97b7d

import Definitions.hex_ef.hex_6b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_TsumThree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option maxHeartbeats 4000000

open Formalism.MainNotions.N.FrobeniusPowerSeries

theorem solution (l : ℕ) (hl : 11 ≤ l) (b wm S η b₁ H : ℕ)
    (hb : 1 ≤ b) (hη : 20 * η ≤ b) (hS : 20 * S ≤ b)
    (hwm : 20 * wm ≤ b) (hb₁ : b ≤ b₁) (hH : H ≤ b + 2 * η + S)
    (hsm : 40 * Sg l (b + η + S) wm S η ≤ (b : ℝ) / 4) (a : ℝ)
    (ha : a ≤ (H : ℝ) * (2 * l - 1) / ((l : ℝ) - 1) ^ 2 + cW l H + 1) :
    2 * a + η + 1 ≤ (b₁ : ℝ) := by
  have hlR : (11 : ℝ) ≤ l := by exact_mod_cast hl
  have hlpos : 0 < (l : ℝ) := by linarith
  have hlone : 1 < (l : ℝ) := by linarith
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hηR : 20 * (η : ℝ) ≤ b := by exact_mod_cast hη
  have hSR : 20 * (S : ℝ) ≤ b := by exact_mod_cast hS
  have hb₁R : (b : ℝ) ≤ b₁ := by exact_mod_cast hb₁
  have hHR : (H : ℝ) ≤ b + 2 * η + S := by exact_mod_cast hH
  have hh : (1 : ℝ) ≤ (b + η + S : ℕ) := by
    exact_mod_cast (by omega : 1 ≤ b + η + S)
  have hdiv₁ : 0 ≤ ((b + η + S : ℕ) : ℝ) / (l : ℝ) ^ 2 :=
    div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hdiv₂ : 0 ≤ ((wm : ℝ) + S + η) / l :=
    div_nonneg (by positivity) hlpos.le
  have hlog : 0 ≤ Real.logb l (2 * ((b + η + S : ℕ) : ℝ)) :=
    Real.logb_nonneg hlone (by linarith)
  have hSg : 1 ≤ Sg l (b + η + S) wm S η := by
    unfold Sg
    linarith
  have hbLarge : (160 : ℝ) ≤ b := by linarith
  have hlogH : 0 ≤ Real.logb l ((H : ℝ) + 1) :=
    Real.logb_nonneg hlone (by
      have hH0 : 0 ≤ (H : ℝ) := Nat.cast_nonneg H
      linarith)
  have hHarg : (H : ℝ) + 1 ≤ 2 * ((b + η + S : ℕ) : ℝ) := by
    simp only [Nat.cast_add]
    linarith [show (0 : ℝ) ≤ S from Nat.cast_nonneg S]
  have hlog_le : Real.logb l ((H : ℝ) + 1) ≤
      Real.logb l (2 * ((b + η + S : ℕ) : ℝ)) :=
    Real.logb_le_logb_of_le hlone (by positivity) hHarg
  have hcw : (cW l H : ℝ) ≤ Sg l (b + η + S) wm S η + 1 := by
    have harg : 0 ≤ 1 + Real.logb l ((H : ℝ) + 1) := by linarith
    have hceil := (Nat.ceil_lt_add_one harg).le
    unfold cW Sg
    linarith
  have hden : 0 < ((l : ℝ) - 1) ^ 2 := by
    have : 0 < (l : ℝ) - 1 := by linarith
    positivity
  have hcoef : (2 * (l : ℝ) - 1) / ((l : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
    apply (div_le_iff₀ hden).2
    nlinarith [sq_nonneg ((l : ℝ) - 10)]
  have hterm : (H : ℝ) * (2 * l - 1) / ((l : ℝ) - 1) ^ 2 ≤ (H : ℝ) / 4 := by
    simpa only [div_eq_mul_inv, mul_assoc, one_mul] using
      mul_le_mul_of_nonneg_left hcoef (Nat.cast_nonneg H)
  linarith
