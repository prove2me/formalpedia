-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a301483
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:57:34.834624+00:00
-- url     : https://prove2.me/submissions/3e9d4539-d7c0-4883-8c4e-c0b71678f651

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib
import Definitions.hex_41.hex_18.Def_Sublemma_Rem_oeis_a301483

set_option autoImplicit false

open Problem
open PowerSeries

-- Credit: @cole-dexter and GPT-6 via Codex. Earlier submission with Fable 5.2.

open Problem PowerSeries

namespace Barker

def b : ℕ → ℤ
  | 0 => 1
  | 1 => 3
  | 2 => 11
  | n + 3 => 3 * b (n + 2) + 3 * b (n + 1) + b n - 1

-- Two consecutive errors stay in (0,1) and have sum below 3/2. Their affine recurrence
-- maps this region back into itself, without a separate decay estimate.
lemma floors (c : ℝ) (hpos : 0 < c) (hc : c ^ 3 = 2) (n : ℕ) :
    ⌊(b n : ℝ) / (c - 1)⌋ = b (n + 1) := by
  have l : 1.259 < c := by nlinarith [sq_nonneg (c - 1.259)]
  have u : c < 1.26 := by nlinarith [sq_nonneg (c - 1.26)]
  let e (i : ℕ) := (1 + c + c ^ 2) * b i - b (i + 1)
  have step (i : ℕ) : e (i + 1 + 1) =
      1 - (c + c ^ 2 - 2) * e (i + 1) - (c - 1) * e i := by
    simp only [e, b]
    push_cast
    linear_combination ((c + 2) * (b (i + 1) : ℝ) + b i) * hc
  have bound : 0 < e n ∧ e n < 1 ∧ 0 < e (n + 1) ∧ e (n + 1) < 1 ∧ e n + e (n + 1) < 1.5 := by
    induction n with
    | zero => simp [e, b]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith
    | succ n ih =>
      obtain ⟨x, _, y, z, s⟩ := ih
      have h : 0.8 < c + c ^ 2 - 2 := by nlinarith
      have k : c + c ^ 2 - 2 < 0.85 := by nlinarith
      rw [step]
      refine ⟨y, z, ?_, ?_, ?_⟩ <;> nlinarith
  rw [Int.floor_eq_iff, show (b n : ℝ) / (c - 1) = (1 + c + c ^ 2) * b n by
    rw [div_eq_iff (by linarith : c - 1 ≠ 0)]
    linear_combination -(b n : ℝ) * hc]
  unfold e at bound
  constructor <;> linarith [bound.1, bound.2.1]

end Barker

open Barker in
theorem solution :
    ((1 - X) * (1 - 3 * X - 3 * X ^ 2 - X ^ 3) * PowerSeries.mk a =
      (X * (1 - X - X ^ 2) : PowerSeries ℤ)) ∧
    ∀ n : ℕ, 4 < n → a n = 4 * a (n - 1) - 2 * a (n - 3) - a (n - 4) := by
  have eq (n : ℕ) : a (n + 1) = b n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [a, ih]
      apply floors
      · positivity
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
  have recn (n : ℕ) (hn : 4 < n) : a n = 4 * a (n - 1) - 2 * a (n - 3) - a (n - 4) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp [eq, b]
    ring
  refine ⟨?_, recn⟩
  ext n
  rw [show ((1 - X) * (1 - 3 * X - 3 * X ^ 2 - X ^ 3) : ℤ⟦X⟧) =
        1 - C 4 * X ^ 1 + C 2 * X ^ 3 + X ^ 4 by simp only [map_ofNat]; ring,
      show (X * (1 - X - X ^ 2) : ℤ⟦X⟧) = X ^ 1 - X ^ 2 - X ^ 3 by ring]
  simp only [sub_mul, add_mul, mul_assoc, one_mul, map_add, map_sub, coeff_C_mul,
    coeff_X_pow_mul', coeff_mk, coeff_X_pow]
  rcases n with _ | _ | _ | _ | _ | n
  all_goals simp [eq, b, show a 0 = 0 from rfl] <;> ring
